import GBLinnikTransferFirstAxisReplay

namespace GBLinnikTransfer
open MeasureTheory Finset

noncomputable def rawCos (s : ℕ) (x : ℝ) :=
  Real.cos (2*Real.pi*((2:ℝ)^s*x))

theorem runState_phase_window {B M s : ℕ} {x : ℝ} {v : RunState}
    (hs : 0 < s) (hx : 0 ≤ x)
    (hv : correctRun B M (B+s-1) (bitPrefix (B+s-1) (2*x)) v) :
    (v.1 : ℝ)/(2:ℝ)^B ≤ Int.fract ((2:ℝ)^s*x) ∧
      Int.fract ((2:ℝ)^s*x) < ((v.1 : ℝ)+1)/(2:ℝ)^B := by
  have hs1 : 1+(B+s-1) = B+s := by omega
  have hpos : 0 ≤ (⌊(2:ℝ)^(B+s)*x⌋ : ℤ) := Int.floor_nonneg.mpr (by positivity)
  have hnat : ((bitPrefix (B+s) x : ℕ):ℤ) = ⌊(2:ℝ)^(B+s)*x⌋ := Int.toNat_of_nonneg hpos
  have hw : window B ((2:ℝ)^s*x) = (v.1:ℤ) := by
    rw [window_eq_emod, ← mul_assoc, ← pow_add,← hnat,
      show (2:ℤ)^B = ((2^B:ℕ):ℤ) by push_cast; rfl, ← Int.natCast_mod,
      ← show v.1 = bitPrefix (B+s) x % 2^B by simpa only [bitPrefix_shift,hs1] using hv.1]
  have hr : Int.fract ((2:ℝ)^s*x) ∈ cell B (v.1:ℤ) :=
    (mem_cell_floor _ _ _).mpr hw
  simpa [cell] using hr

noncomputable def axisG (s : ℕ) (a : ℚ) (x : ℝ) := Real.exp ((a:ℝ)*rawCos s x)

theorem axisG_weight_sound {s : ℕ} (hs : 0 < s) {x : ℝ} (hx : 0 ≤ x)
    {v : RunState} (hv : correctRun 12 35 (12+s-1) (bitPrefix (12+s-1) (2*x)) v)
    (a : ℚ) (ha0 : 0 ≤ a) (ha1 : a ≤ 29/20) :
    axisG s a x / 2 ≤ (vectorRead (firstAxisWeight a) v.1 : ℝ)/axisScale := by
  have hv0 : v.1 < 2*2048 := by rw [hv.1]; exact Nat.mod_lt _ (by decide)
  have hv' := runState_phase_window hs hx hv
  have hw := axisWeightI_sound hv0 a ha0 ha1
    (x:=Int.fract ((2:ℝ)^s*x))
    (by norm_num at hv' ⊢; exact hv'.1)
    (by norm_num at hv' ⊢; exact hv'.2.le)
  have hcos : Real.cos (2*Real.pi*Int.fract ((2:ℝ)^s*x)) = rawCos s x := by
    unfold rawCos Int.fract
    rw [mul_sub, mul_comm (2*Real.pi) (⌊(2:ℝ)^s*x⌋:ℝ), Real.cos_periodic.sub_int_mul_eq]
  rw [hcos] at hw
  unfold firstAxisWeight vectorRead
  rw [dite_eq_left (show v.1 < 2^12 from hv0), Vector.getElem_ofFn]
  exact hw

#print axioms axisG_weight_sound

def axisWin (a : ℚ) (v : RunState) : ℕ := vectorRead (firstAxisWeight a) v.1

noncomputable def axisRows : ℕ → List ℚ → List RunRow
  | _, [] => []
  | s, a::as_ => (axisG s a, fun v => (axisWin a v:ℝ)/axisScale) :: axisRows (s+1) as_

theorem axisRows_length (s : ℕ) (cs : List ℚ) : (axisRows s cs).length = cs.length := by
  induction cs generalizing s with
  | nil => rfl
  | cons a t ih => simp [axisRows,ih]

private lemma axisRows_good (x : ℝ) (hx : 0 ≤ x) (s : ℕ) (hs : 0 < s)
    (cs : List ℚ) (hc : ∀ a ∈ cs, 0 ≤ a ∧ a ≤ 29/20) : RunGood 12 35 x s (axisRows s cs) := by
  induction cs generalizing s with
  | nil => trivial
  | cons a t ih =>
    have ha := hc a (by simp)
    refine ⟨⟨Real.exp_nonneg _, ?_⟩,ih (s+1) (by omega) (fun a hm => hc a (List.mem_cons_of_mem _ hm))⟩
    intro v hv
    have h := axisG_weight_sound hs hx hv a ha.1 ha.2
    change axisG s a x ≤ 2*((axisWin a v:ℝ)/axisScale)
    change axisG s a x / 2 ≤ (axisWin a v:ℝ)/axisScale at h
    linarith [h]

private lemma axisRows_nonneg (cs : List ℚ) (s : ℕ) :
    ∀ rw ∈ axisRows s cs, ∀ v, 0 ≤ rw.2 v := by
  induction cs generalizing s with
  | nil => simp [axisRows]
  | cons a t ih =>
    intro rw hm v
    simp only [axisRows,List.mem_cons] at hm
    rcases hm with (rfl|hm)
    · dsimp only
      positivity
    · exact ih _ _ hm _

private lemma axisRows_integer_match (cs : List ℚ) (s t : ℕ) :
    List.Forall₂ (fun p q => p.1 = q.1 ∧ ∀ j, 0 ≤ p.2 j ∧ p.2 j ≤ (q.2 j : ℝ)/axisScale)
      (runRows 12 35 36 s ((axisRows t cs).map Prod.snd))
      (runRows 12 35 36 s (cs.map axisWin)) := by
  induction cs generalizing s t with
  | nil => exact List.Forall₂.nil
  | cons a cs ih =>
    rw [axisRows,List.map_cons,List.map_cons,runRows,runRows]
    exact List.Forall₂.cons ⟨rfl,fun j => ⟨by positivity,le_rfl⟩⟩ (ih _ _)

noncomputable def axisSignal (last : ℚ) : ℕ → List ℚ → ℝ → ℝ
  | s, [] => fun x => (last:ℝ)*rawCos s x
  | s, a::as_ => fun x => (a:ℝ)*rawCos s x+axisSignal last (s+1) as_ x

theorem axisSignal_cont (last : ℚ) (s : ℕ) (cs : List ℚ) :
    Continuous (axisSignal last s cs) := by
  induction cs generalizing s with
  | nil => unfold axisSignal rawCos; fun_prop
  | cons a cs ih =>
    have hc : Continuous (fun x => (a:ℝ)*rawCos s x) := by unfold rawCos; fun_prop
    exact hc.add (ih (s+1))

private lemma axisRunProd_scaled (last : ℚ) (s : ℕ) (cs : List ℚ) (x : ℝ) :
    runProd (axisRows s cs) (fun x => (axisScale:ℝ)*axisG (s+cs.length) last x) x =
      (axisScale:ℝ)*Real.exp (axisSignal last s cs x) := by
  induction cs generalizing s with
  | nil =>
    simp [axisRows,runProd,axisSignal,axisG]
  | cons a cs ih =>
    simp only [axisRows,runProd,List.map_cons,List.prod_cons,List.length_cons,axisSignal]
    rw [show s+(cs.length+1)=s+1+cs.length by omega, mul_assoc]
    have hn := ih (s+1)
    unfold runProd at hn
    rw [hn, Real.exp_add]
    unfold axisG
    ring

theorem axisRestrictedIntegral_bound (cs : List ℚ) (last : ℚ)
    (hc : ∀ a ∈ cs, 0 ≤ a ∧ a ≤ 29/20) (hl : 0 ≤ last ∧ last ≤ 29/20)
    {E : Set ℝ} (hE : MeasurableSet E) (hsub : E ⊆ Set.Ico 0 1)
    (hret : ∀ x ∈ E, ∀ k ≤ 36, ¬extremeCylinder 35 (Int.fract ((2:ℝ)^k*x))) :
    (∫ x in E, Real.exp (axisSignal last 1 cs x)) ≤
      ((∑ j ∈ range (2^12), guardedScheduleNat axisScale
        (runRows 12 35 36 1 (cs.map axisWin)) (fun v => 2*axisWin last v) (runInit 12 j) : ℕ):ℝ) /
        ((axisScale:ℝ)*(2:ℝ)^12) := by
  let xs := axisRows 1 cs
  let f (x : ℝ) := (axisScale:ℝ)*axisG (1+cs.length) last x
  let F (v : RunState) : ℝ := (2:ℝ)*axisWin last v
  have hLen : xs.length = cs.length := axisRows_length 1 cs
  have heq : runProd xs f = fun x => (axisScale:ℝ)*Real.exp (axisSignal last 1 cs x) :=
    funext (axisRunProd_scaled last 1 cs)
  have hCP : Continuous (fun x => (axisScale:ℝ)*Real.exp (axisSignal last 1 cs x)) :=
    continuous_const.mul (Real.continuous_exp.comp (axisSignal_cont last 1 cs))
  have hI : Integrable (runProd xs f) (volume.restrict E) := by
    rw [heq]
    change IntegrableOn _ E volume
    refine (hCP.continuousOn.integrableOn_Icc : IntegrableOn _ (Set.Icc (0:ℝ) 1) volume).mono_set ?_
    exact hsub.trans Set.Ico_subset_Icc_self
  have hF : ∀ x ∈ E, ∀ v,
      correctRun 12 35 (12+xs.length) (bitPrefix (12+xs.length) (2*x)) v → f x ≤ F v := by
    intro x hx v hv
    have hv' : correctRun 12 35 (12+(1+cs.length)-1) (bitPrefix (12+(1+cs.length)-1) (2*x)) v := by
      rw [show 12+(1+cs.length)-1=12+xs.length by omega]
      exact hv
    have h := axisG_weight_sound (by omega : 0 < 1+cs.length) (hsub hx).1 hv' last hl.1 hl.2
    change axisG (1+cs.length) last x / 2 ≤ (axisWin last v:ℝ)/axisScale at h
    have hp : (0:ℝ) < axisScale := by norm_num [axisScale]
    have hx' := (le_div_iff₀ hp).mp h
    dsimp [f,F]
    nlinarith only [hx']
  have hr := runIntegral_le (B:=12) (M:=35) (K:=36) (by decide) (by decide) xs f F
    hE hsub hret hI (axisRows_nonneg cs 1) (fun v => by dsimp [F]; positivity)
    (fun x hx => axisRows_good x (hsub hx).1 1 (by decide) cs hc)
    (fun x hx => by dsimp [f,axisG]; positivity) hF
  rw [heq, integral_const_mul] at hr
  have hi := guarded_le_nat (σ:=RunState) axisScale (by norm_num [axisScale])
    (axisRows_integer_match cs 1 1) (f:=F) (fI:=fun v => 2*axisWin last v) (fun v => by push_cast; rfl)
  have hi' := div_le_div_of_nonneg_right
    (Finset.sum_le_sum (s:=range (2^12)) fun j _ => hi (runInit 12 j)) (by positivity : (0:ℝ) ≤ 2^12)
  have hb := hr.trans hi'
  apply (le_div_iff₀ (by norm_num [axisScale])).mpr
  have hh := (le_div_iff₀ (by positivity : (0:ℝ) < 2^12)).mp hb
  push_cast
  convert hh using 1 <;> ring

#print axioms axisRestrictedIntegral_bound

def firstAxisCoeffs : List ℚ := 29/60 :: 29/30 :: List.replicate 67 (29/20:ℚ) ++ [29/30]

theorem firstAxis_integer_input_match :
    firstAxisCoeffs.map axisWin = firstAxisPack.1 ∧
      (fun v => 2*axisWin (29/60) v) = firstAxisPack.2 := by
  constructor
  · simp [firstAxisCoeffs, firstAxisPack]
    exact ⟨rfl,rfl,rfl,rfl⟩
  · rfl

/-- First actual L=71 axis tail. The only numerical input is the closed Nat
inequality for the cached 4096-state recurrence. -/
theorem firstAxis_actual_tail
    (hn : firstAxisTotal ≤ 27033780573442160934969300477903580419817974445218)
    {E : Set ℝ} (hE : MeasurableSet E) (hsub : E ⊆ Set.Ico 0 1)
    (hret : ∀ x ∈ E, ∀ k ≤ 36, ¬extremeCylinder 35 (Int.fract ((2:ℝ)^k*x))) :
    (volume.restrict E).real
      {x | (29/20:ℝ)*(84293/100000)*69 ≤ axisSignal (29/60) 1 firstAxisCoeffs x} ≤
      (25817/20000000000000000000:ℝ) := by
  let g := axisSignal (29/60) 1 firstAxisCoeffs
  let T : ℝ := 27033780573442160934969300477903580419817974445218
  let c : ℝ := (29/20:ℝ)*(84293/100000)*69
  have hc (a : ℚ) (ha : a ∈ firstAxisCoeffs) : 0 ≤ a ∧ a ≤ 29/20 := by
    simp [firstAxisCoeffs] at ha
    rcases ha with (rfl|rfl|rfl|rfl) <;> norm_num
  have hM := axisRestrictedIntegral_bound firstAxisCoeffs (29/60) hc (by norm_num) hE hsub hret
  rw [firstAxis_integer_input_match.1, firstAxis_integer_input_match.2, ← firstAxisTotal_eq_schedule] at hM
  have hn' : (firstAxisTotal:ℝ) ≤ T := by dsimp [T]; exact_mod_cast hn
  have hI : Integrable (fun x => Real.exp (g x)) (volume.restrict E) := by
    have hCP : Continuous (fun x => Real.exp (g x)) :=
      Real.continuous_exp.comp (axisSignal_cont _ _ _)
    change IntegrableOn _ E volume
    exact (hCP.continuousOn.integrableOn_Icc : IntegrableOn _ (Set.Icc (0:ℝ) 1) volume).mono_set
      (hsub.trans Set.Ico_subset_Icc_self)
  have hb : (∫ x in E, Real.exp (g x)) ≤ T / ((axisScale:ℝ)*(2:ℝ)^12) :=
    hM.trans (div_le_div_of_nonneg_right hn' (by positivity))
  have h := chernoff (volume.restrict E) g 1 c (T / ((axisScale:ℝ)*(2:ℝ)^12))
    (by norm_num) (by simpa only [one_mul] using hI) (by simpa only [one_mul] using hb)
  have h' : (volume.restrict E).real {x | c ≤ g x} ≤
      T / ((axisScale:ℝ)*(2:ℝ)^12) * Real.exp (-c) := by
    simpa only [neg_one_mul] using h
  refine h'.trans ?_
  rw [show (axisScale:ℝ) = (2:ℝ)^80 by norm_num [axisScale]]
  exact firstAxis_numeric_chernoff

#print axioms firstAxis_actual_tail
end GBLinnikTransfer

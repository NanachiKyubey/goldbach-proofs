import GBLinnikTransferAxisAnalytic
import GBLinnikGatedForwardRun

open Set MeasureTheory Finset
noncomputable section
namespace GBLinnikGatedAxisWide
open GBLinnikTransfer

def wideExpErr : ℚ := 2*(3:ℚ)^24/(Nat.factorial 24)
def wideExpUpper (z : ℚ) : ℚ := axisExpPoly z + wideExpErr
def wideWeightI (c : ℚ) (H j : ℕ) : ℕ :=
  (⌈wideExpUpper (c*axisCapQ H j)*axisScale/2⌉ : ℤ).toNat

theorem wideWeightI_sound {H j : ℕ} (hj : j < 2*H) (c : ℚ) (hc0 : 0 ≤ c) (hc1 : c ≤ 54/25)
    {x : ℝ} (hx : (j:ℝ)/(2*(H:ℝ)) ≤ x) (hx' : x ≤ ((j:ℝ)+1)/(2*(H:ℝ))) :
    Real.exp ((c:ℝ)*Real.cos (2*Real.pi*x))/2 ≤ (wideWeightI c H j:ℝ)/axisScale := by
  let z : ℚ := c*axisCapQ H j
  have hC0 : (0:ℝ) ≤ c := by exact_mod_cast hc0
  have hZQ : |z| ≤ (3:ℚ) := by
    unfold z
    rw [abs_mul,abs_of_nonneg hc0]
    have hcap := axisCapQ_abs hj
    have h' : |axisCapQ H j| ≤ (101/100:ℚ) := by
      apply Rat.cast_le (K:=ℝ).mp
      simpa only [Rat.cast_abs, Rat.cast_div, Rat.cast_ofNat] using hcap
    calc
      _ ≤ (54/25:ℚ)*(101/100) := mul_le_mul hc1 h' (abs_nonneg _) (by norm_num)
      _ ≤ (3:ℚ) := by norm_num
  have hZ : |(z:ℝ)| ≤ 3 := by
    simpa only [Rat.cast_abs,Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hZQ
  have ht := exp_taylor_general (n:=24) (A:=3) hZ (by norm_num)
  have ht' : Real.exp (z:ℝ) ≤ (wideExpUpper z:ℝ) := by
    unfold wideExpUpper axisExpPoly wideExpErr
    push_cast
    convert ht using 1 <;> ring
  have ht0 : 0 ≤ wideExpUpper z := by
    exact_mod_cast ((Real.exp_nonneg (z:ℝ)).trans ht')
  have hs0 : (0:ℚ) ≤ axisScale := by positivity
  let u := wideExpUpper z*axisScale/2
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hceil0 : (0:ℤ) ≤ ⌈u⌉ := Int.ceil_nonneg hu
  have hr : u ≤ (wideWeightI c H j:ℚ) := by
    unfold wideWeightI
    change u ≤ (((⌈u⌉ : ℤ).toNat : ℕ):ℚ)
    have hh := Int.toNat_of_nonneg hceil0
    rw [← Int.cast_natCast, hh]
    exact Int.le_ceil _
  have hRR : (u:ℝ) ≤ wideWeightI c H j := by exact_mod_cast hr
  have hExp := (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (axisCapQ_upper hj hx hx') hC0)).trans ht'
  apply (le_div_iff₀ (by norm_num [axisScale])).mpr
  have hh := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hExp (by norm_num : (0:ℝ)≤2))
    (show (0:ℝ) ≤ axisScale by positivity)
  apply hh.trans
  unfold u at hRR
  push_cast at hRR
  exact (by simpa only [div_mul_eq_mul_div] using hRR)

def win (B : ℕ) (a : ℚ) (v : RunState) : ℝ :=
  (wideWeightI a (2^B) v.1:ℝ)/axisScale

theorem window_sound {B M s : ℕ} (hs : 0<s) {x : ℝ} (hx : 0≤x)
    {v : RunState} (hv : correctRun (B+1) M ((B+1)+s-1) (bitPrefix ((B+1)+s-1) (2*x)) v)
    (a : ℚ) (ha0 : 0≤a) (ha1 : a≤54/25) :
    axisG s a x / 2 ≤ win B a v := by
  have hpow : (2:ℕ)^(B+1)=2*2^B := by rw [pow_succ,mul_comm]
  have hpow' : (2:ℝ)^(B+1)=2*((2:ℕ)^B:ℝ) := by
    rw [pow_succ,mul_comm]
    push_cast
    rfl
  have hv0 : v.1<2*2^B := by
    rw [hv.1,←hpow]
    exact Nat.mod_lt _ (by positivity)
  have hp := runState_phase_window hs hx hv
  rw [hpow'] at hp
  have hw := wideWeightI_sound hv0 a ha0 ha1 (x:=Int.fract ((2:ℝ)^s*x))
    (by push_cast; exact hp.1) (by push_cast; exact hp.2.le)
  have hcos : Real.cos (2*Real.pi*Int.fract ((2:ℝ)^s*x))=rawCos s x := by
    unfold rawCos Int.fract
    rw [mul_sub,mul_comm (2*Real.pi) (⌊(2:ℝ)^s*x⌋:ℝ),Real.cos_periodic.sub_int_mul_eq]
  rw [hcos] at hw
  exact hw

def rows (B : ℕ) : ℕ → List ℚ → List RunRow
  | _, [] => []
  | s,a::as => (axisG s a,win B a)::rows B (s+1) as

theorem rows_len (B s : ℕ) (cs : List ℚ) : (rows B s cs).length=cs.length := by
  induction cs generalizing s with
  | nil => rfl
  | cons a cs ih => simp [rows,ih]

theorem rows_fst_snd (B s : ℕ) (cs : List ℚ) :
    (rows B s cs).map Prod.snd = cs.map (win B) := by
  induction cs generalizing s with
  | nil => rfl
  | cons a cs ih => simp [rows,ih]

theorem rows_positive (B s : ℕ) (cs : List ℚ) :
    ∀ r∈ rows B s cs, ∀ v, 0≤r.2 v := by
  induction cs generalizing s with
  | nil => simp [rows]
  | cons a cs ih =>
    intro r hr v
    simp only [rows,List.mem_cons] at hr
    rcases hr with rfl|hr
    · dsimp [win]; positivity
    · exact ih _ _ hr v

theorem rows_good (B M : ℕ) {s : ℕ} (hs : 0<s) {x : ℝ} (hx : 0≤x)
    (cs : List ℚ) (hc : ∀ a∈cs, 0≤a ∧ a≤54/25) :
    RunGood (B+1) M x s (rows B s cs) := by
  induction cs generalizing s with
  | nil => trivial
  | cons a cs ih =>
    obtain ⟨h0,h1⟩ := hc a (by simp)
    refine ⟨⟨Real.exp_nonneg _,fun v hv => ?_⟩,ih (by omega) (fun b hb => hc b (by simp [hb]))⟩
    linarith only [window_sound hs hx hv a h0 h1]

theorem rows_product (B s : ℕ) (cs : List ℚ) (last : ℚ) (x : ℝ) :
    runProd (rows B s cs) (axisG (s+cs.length) last) x =
      Real.exp (axisSignal last s cs x) := by
  induction cs generalizing s with
  | nil => simp [rows,runProd,axisG,axisSignal]
  | cons a cs ih =>
    have h : s+(a::cs).length=s+1+cs.length := by simp; omega
    rw [h]
    simp only [rows,runProd,List.map_cons,List.prod_cons,mul_assoc,axisSignal]
    change axisG s a x * runProd (rows B (s+1) cs) (axisG (s+1+cs.length) last) x = _
    rw [ih,Real.exp_add]
    rfl

theorem wide_restricted_integral {B M K : ℕ} (hM : B+1≤M)
    (cs : List ℚ) (last : ℚ) (hc : ∀ a∈cs, 0≤a ∧ a≤54/25)
    (hl : 0≤last ∧ last≤54/25)
    {E : Set ℝ} (hE : MeasurableSet E) (hsub : E⊆Ico 0 1)
    (hret : ∀ x∈E, ∀ k≤K, ¬ extremeCylinder M (Int.fract ((2:ℝ)^k*x))) :
    (∫ x in E, Real.exp (axisSignal last 1 cs x)) ≤
      (∑ j∈range (2^(B+1)), guardedSchedule
        (runRows (B+1) M K 1 (cs.map (win B))) (fun v => 2*win B last v) (runInit (B+1) j)) /
        (2:ℝ)^(B+1) := by
  let xs := rows B 1 cs
  let f := axisG (1+cs.length) last
  let F := fun v : RunState => 2*win B last v
  have hLen : xs.length=cs.length := rows_len _ _ _
  have hprod : runProd xs f = fun x => Real.exp (axisSignal last 1 cs x) :=
    funext (rows_product B 1 cs last)
  have hI : Integrable (runProd xs f) (volume.restrict E) := by
    rw [hprod]
    exact ((Real.continuous_exp.comp (axisSignal_cont last 1 cs)).integrableOn_Icc (μ:=volume)
      (a:=0) (b:=1)).mono_set (hsub.trans Ico_subset_Icc_self)
  have hF : ∀ x∈E, ∀ v,
      correctRun (B+1) M (B+1+xs.length) (bitPrefix (B+1+xs.length) (2*x)) v → f x ≤ F v := by
    intro x hx v hv
    have hv' : correctRun (B+1) M (B+1+(1+cs.length)-1)
      (bitPrefix (B+1+(1+cs.length)-1) (2*x)) v := by
      rw [show B+1+(1+cs.length)-1=B+1+xs.length by omega]
      exact hv
    have he := window_sound (by omega : 0<1+cs.length) (hsub hx).1 hv' last hl.1 hl.2
    dsimp [f,F]
    linarith only [he]
  have h := runIntegral_le (B:=B+1) (M:=M) (K:=K) (by omega) hM xs f F
    hE hsub hret hI (rows_positive B 1 cs) (fun v => by dsimp [F,win]; positivity)
    (fun x hx => rows_good B M (by decide) (hsub hx).1 cs hc)
    (fun x hx => by unfold f axisG; positivity) hF
  rw [hprod,show List.map Prod.snd xs=cs.map (win B) from rows_fst_snd B 1 cs] at h
  exact h

#print axioms wide_restricted_integral
end GBLinnikGatedAxisWide

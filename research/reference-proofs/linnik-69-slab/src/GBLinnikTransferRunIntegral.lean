import GBLinnikTransferRunState

namespace GBLinnikTransfer

abbrev RunRow := (ℝ → ℝ) × (RunState → ℝ)

def runRows {A : Type*} (B M K : ℕ) : ℕ → List (RunState → A) →
    List (Guards RunState × (RunState → A))
  | _, [] => []
  | s, w::ws => (⟨fun i => runStep B M K s i false, fun i => runStep B M K s i true⟩, w) ::
    runRows B M K (s+1) ws

theorem runRows_length {A : Type*} (B M K s : ℕ) (ws : List (RunState → A)) :
    (runRows B M K s ws).length = ws.length := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih => simp [runRows, ih]

def RunGood (B M : ℕ) (x : ℝ) : ℕ → List RunRow → Prop
  | _, [] => True
  | s, (g,w)::ts => (0 ≤ g x ∧ ∀ i, correctRun B M (B+s-1)
      (bitPrefix (B+s-1) (2*x)) i → g x ≤ 2*w i) ∧ RunGood B M x (s+1) ts

noncomputable def runProd (xs : List RunRow) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ((xs.map fun w => w.1 x).prod) * f x

private theorem runProd_nonneg {B M : ℕ} {x : ℝ} {s : ℕ} {xs : List RunRow} {f : ℝ → ℝ}
    (hg : RunGood B M x s xs) (hf : 0 ≤ f x) : 0 ≤ runProd xs f x := by
  induction xs generalizing s with
  | nil => simpa [runProd] using hf
  | cons aw xs ih =>
    rcases aw with ⟨g,w⟩
    have h : runProd ((g,w)::xs) f x = g x * runProd xs f x := by simp [runProd, mul_assoc]
    rw [h]
    exact mul_nonneg hg.1.1 (ih hg.2)

theorem runProd_majorant {B M K s k : ℕ} {x : ℝ} (hB : 1 ≤ B) (hBM : B ≤ M)
    (hs : 0 < s) (hx : 0 ≤ x)
    (hret : ∀ j ≤ K, ¬extremeCylinder M (Int.fract ((2:ℝ)^j*x)))
    (xs : List RunRow) (f : ℝ → ℝ) (F : RunState → ℝ) (v : RunState)
    (hc : x ∈ cell (B+s+xs.length) (k:ℤ))
    (hv : correctRun B M (B+s-1) (bitPrefix (B+s-1) (2*x)) v)
    (hg : RunGood B M x s xs) (hf0 : 0 ≤ f x)
    (hf : ∀ v, correctRun B M (B+s+xs.length-1)
      (bitPrefix (B+s+xs.length-1) (2*x)) v → f x ≤ F v) :
    runProd xs f x ≤ (2:ℝ)^xs.length *
      guardedScore (runRows B M K s (xs.map Prod.snd)) F v (k % 2^xs.length) := by
  induction xs generalizing s v with
  | nil =>
    simpa [runRows, guardedScore, runProd] using hf v hv
  | cons hrow xs ih =>
    obtain ⟨g,w⟩ := hrow
    have hD : B+s+((g,w)::xs).length = B+(s+1)+xs.length := by simp; omega
    have hc' := hD ▸ hc
    have he₁ : (B+s-1)+1 = B+s := by omega
    have hp₁ : bitPrefix (B+s-1) (2*x) = k / 2^(xs.length+1) := by
      rw [bitPrefix_shift, bitPrefix_on_cell (D := B+s+((g,w)::xs).length) (by simp; omega) hc]
      have : B+s+((g,w)::xs).length-(1+(B+s-1)) = xs.length+1 := by simp; omega
      rw [this]
    have hp₂ : bitPrefix (B+s) (2*x) = k / 2^xs.length := by
      rw [bitPrefix_shift, bitPrefix_on_cell (D := B+s+((g,w)::xs).length) (by simp; omega) hc]
      have : B+s+((g,w)::xs).length-(1+(B+s)) = xs.length := by simp; omega
      rw [this]
    let left := k%2^(xs.length+1) < 2^xs.length
    let b := decide (¬left)
    have hb : bitPrefix (B+s) (2*x) =
        2*bitPrefix (B+s-1) (2*x)+(if b then 1 else 0) := by
      rw [hp₁,hp₂,lowBits_append]
      by_cases h : left <;> simp [b,left] at h ⊢ <;> simp [h]
    obtain ⟨v',hstep,hv'⟩ := runStep_correct hB hBM hs hx hret b v hb hv
    have hvs : correctRun B M (B+(s+1)-1) (bitPrefix (B+(s+1)-1) (2*x)) v' := by
      simpa only [show B+(s+1)-1=B+s by omega] using hv'
    have hf' : ∀ u, correctRun B M (B+(s+1)+xs.length-1)
        (bitPrefix (B+(s+1)+xs.length-1) (2*x)) u → f x ≤ F u := by
      simpa only [hD] using hf
    have hg' := ih (s := s+1) (v := v') (by omega) hc' hvs hg.2 hf'
    have hprod := runProd_nonneg hg.2 hf0
    have hw0 : 0 ≤ w v := by have h := hg.1.2 v hv; linarith [hg.1.1]
    have hmul := (mul_le_mul_of_nonneg_right (hg.1.2 v hv) hprod).trans
      (mul_le_mul_of_nonneg_left hg' (show 0 ≤ 2*w v by positivity))
    rw [show runProd ((g,w)::xs) f x = g x * runProd xs f x by simp [runProd, mul_assoc]]
    refine hmul.trans_eq ?_
    simp only [List.length_cons,List.map_cons,runRows,guardedScore,runRows_length,List.length_map]
    by_cases hleft : left
    · have hbf : b = false := by simp [b,hleft]
      have hdrop := lowBits_drop k xs.length
      rw [ite_eq_left hleft] at hdrop
      simp only [left] at hleft
      rw [ite_eq_left hleft, hdrop, ← hbf, hstep]
      simp only [orZero, Option.elim_some, pow_succ]
      ring
    · have hbt : b = true := by simp [b,hleft]
      have hdrop := lowBits_drop k xs.length
      rw [ite_eq_right hleft] at hdrop
      simp only [left] at hleft
      rw [ite_eq_right hleft, hdrop, ← hbt, hstep]
      simp only [orZero, Option.elim_some, pow_succ]
      ring

#print axioms runProd_majorant

open MeasureTheory Finset

private theorem nonneg_guardedScore {σ : Type*} (xs : List (Guards σ × (σ → ℝ)))
    (f : σ → ℝ) (hf : ∀ j, 0 ≤ f j)
    (hw : ∀ p ∈ xs, ∀ j, 0 ≤ p.2 j) :
    ∀ j k, 0 ≤ guardedScore xs f j k := by
  induction xs with
  | nil => intro j k; exact hf j
  | cons h xs ih =>
    rcases h with ⟨G,w⟩
    intro j k
    rw [guardedScore]
    apply mul_nonneg (hw (G,w) (by simp) j)
    have htail := ih (fun p hp => hw p (List.mem_cons_of_mem _ hp))
    split
    · cases h : G.left j with
      | none => simp [orZero,h]
      | some v => simpa [orZero,h] using htail v k
    · cases h : G.right j with
      | none => simp [orZero,h]
      | some v => simpa [orZero,h] using htail v (k-2^xs.length)

private theorem runRows_nonneg {B M K s : ℕ} {xs : List RunRow}
    (hw : ∀ rw ∈ xs, ∀ v, 0 ≤ rw.2 v) :
    ∀ a ∈ runRows B M K s (xs.map Prod.snd), ∀ j, 0 ≤ a.2 j := by
  induction xs generalizing s with
  | nil => simp [runRows]
  | cons p ts ih =>
    intro a ha j
    simp only [List.map_cons,runRows,List.mem_cons] at ha
    rcases ha with (rfl | ha)
    · exact hw p (by simp) j
    · exact ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) a ha j

/-- Exact short-run transfer on the desired restricted Lebesgue measure.
Hypotheses on the weights are solely local state-window envelopes. The excluded
arc condition is connected to the actual compressed run-register transition. -/
theorem runIntegral_le {B M K : ℕ} (hB : 1 ≤ B) (hBM : B ≤ M)
    (xs : List RunRow) (f : ℝ → ℝ) (F : RunState → ℝ)
    {E : Set ℝ} (hE : MeasurableSet E) (hsub : E ⊆ Set.Ico 0 1)
    (hret : ∀ x ∈ E, ∀ k ≤ K, ¬extremeCylinder M (Int.fract ((2:ℝ)^k*x)))
    (hI : Integrable (runProd xs f) (volume.restrict E))
    (hGn : ∀ rw ∈ xs, ∀ v, 0 ≤ rw.2 v) (hFn : ∀ v, 0 ≤ F v)
    (hG : ∀ x ∈ E, RunGood B M x 1 xs) (hfp : ∀ x ∈ E, 0 ≤ f x)
    (hF : ∀ x ∈ E, ∀ v, correctRun B M (B+xs.length)
      (bitPrefix (B+xs.length) (2*x)) v → f x ≤ F v) :
    (∫ x in E, runProd xs f x) ≤
      (∑ j ∈ range (2^B), guardedSchedule (runRows B M K 1 (xs.map Prod.snd)) F (runInit B j)) / (2:ℝ)^B := by
  let rs := runRows B M K 1 (xs.map Prod.snd)
  let init : ℕ → RunState := fun j => runInit B (j%2^B)
  have hlen : rs.length = xs.length := by simp [rs,runRows_length]
  have H := guarded_cylinder_integral (B := B+1) rs F init hE hsub (runProd xs f) hI
    (fun j _ r _ => nonneg_guardedScore rs F hFn (runRows_nonneg hGn) (init j) r)
  have hM := H (fun x hx k hk hc => by
    have hx0 : 0 ≤ x := (hsub hx).1
    rw [hlen] at hc ⊢
    have hb' : bitPrefix B (2*x) = k/2^xs.length := by
      rw [bitPrefix_shift, bitPrefix_on_cell (D := B+1+xs.length) (by omega) hc]
      congr 2; omega
    have hB' : B+1-1 = B := by omega
    have hv : correctRun B M (B+1-1) (bitPrefix (B+1-1) (2*x)) (init (k/2^xs.length)) := by
      rw [hB',hb']
      exact runInit_correct _ _ _
    exact runProd_majorant hB hBM (by decide) hx0 (hret x hx) xs f F _ hc hv (hG x hx)
      (hfp x hx) (by simpa only [show B+1+xs.length-1=B+xs.length by omega] using hF x hx))
  refine hM.trans_eq ?_
  rw [pow_succ, Nat.mul_two, Finset.sum_range_add]
  have hA : ∑ i ∈ range (2^B), guardedSchedule rs F (init i) =
      ∑ i ∈ range (2^B), guardedSchedule rs F (runInit B i) := by
    exact Finset.sum_congr rfl fun i hi => by
      simp [init, Nat.mod_eq_of_lt (Finset.mem_range.mp hi)]
  have hA' : ∑ i ∈ range (2^B), guardedSchedule rs F (init (2^B+i)) =
      ∑ i ∈ range (2^B), guardedSchedule rs F (runInit B i) := by
    exact Finset.sum_congr rfl fun i hi => by
      simp [init, Nat.add_mod_left, Nat.mod_eq_of_lt (Finset.mem_range.mp hi)]
  rw [hA,hA',pow_succ]
  change (_ + _) / ((2:ℝ)^B * 2) = _
  ring

#print axioms runIntegral_le

theorem runIntegral_le_int {B M K d U : ℕ} (hB : 1 ≤ B) (hBM : B ≤ M) (hd : 0 < d)
    (xs : List RunRow) (f : ℝ → ℝ) (F : RunState → ℝ) (FI : RunState → ℕ)
    (wi : List (RunState → ℕ))
    {E : Set ℝ} (hE : MeasurableSet E) (hsub : E ⊆ Set.Ico 0 1)
    (hret : ∀ x ∈ E, ∀ k ≤ K, ¬extremeCylinder M (Int.fract ((2:ℝ)^k*x)))
    (hI : Integrable (runProd xs f) (volume.restrict E))
    (hGn : ∀ rw ∈ xs, ∀ v, 0 ≤ rw.2 v) (hFn : ∀ v, 0 ≤ F v)
    (hG : ∀ x ∈ E, RunGood B M x 1 xs) (hfp : ∀ x ∈ E, 0 ≤ f x)
    (hF : ∀ x ∈ E, ∀ v, correctRun B M (B+xs.length)
      (bitPrefix (B+xs.length) (2*x)) v → f x ≤ F v)
    (hrows : List.Forall₂ (fun p q => p.1 = q.1 ∧ ∀ j, 0 ≤ p.2 j ∧ p.2 j ≤ (q.2 j : ℝ)/d)
      (runRows B M K 1 (xs.map Prod.snd)) (runRows B M K 1 wi))
    (hf : ∀ j, F j ≤ FI j)
    (hU : (∑ j ∈ range (2^B), guardedScheduleNat d
      (runRows B M K 1 wi) FI (runInit B j)) ≤ U*2^B) :
    (∫ x in E, runProd xs f x) ≤ U := by
  refine (runIntegral_le hB hBM xs f F hE hsub hret hI hGn hFn hG hfp hF).trans ?_
  apply (div_le_iff₀ (show 0 < (2:ℝ)^B by positivity)).mpr
  refine (Finset.sum_le_sum (fun j _ => guarded_le_nat d hd hrows hf (runInit B j))).trans ?_
  exact_mod_cast hU

#print axioms runIntegral_le_int
end GBLinnikTransfer

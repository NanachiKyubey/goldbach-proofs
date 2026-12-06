import Goldbach.DoubleSieve2ProfileMassLev

/-! # Double sieve 2 · A2m: the window profile `φ(S) = 1_{(w(A), w(B)]}(S) · x^{S/336}`

`psiW X A B w = x^{w/336}` for `w(A) < w ≤ w(B)` and `0` otherwise, so that
`psiW (Σ w(tᵢ)) = ∏ tᵢ · 1(A < ∏ tᵢ ≤ B)`. One average of it is at most
`(336/log x)(B - A)` times the indicator of `(w(A) - 1, w(B)]` (`u_psiW_le`). -/

namespace Goldbach

open MeasureTheory Set

noncomputable section

namespace Ds2Am

open DsA1

/-- `x^{w/336}`. -/
def Ex (X : ℕ) (w : ℝ) : ℝ := Real.exp (Real.log (x X) * w / 336)

/-- The window profile. -/
def psiW (X : ℕ) (A B : ℝ) (w : ℝ) : ℝ := if wq X A < w ∧ w ≤ wq X B then Ex X w else 0

lemma Ex_wq {X : ℕ} (hx : 1 < x X) {t : ℝ} (ht : 0 < t) : Ex X (wq X t) = t := exp_wq hx ht

lemma Ex_pos (X : ℕ) (w : ℝ) : 0 < Ex X w := Real.exp_pos _

lemma Ex_mono {X : ℕ} (hx : 1 < x X) {a b : ℝ} (hab : a ≤ b) : Ex X a ≤ Ex X b := by
  have hl : 0 < Real.log (x X) := Real.log_pos hx
  unfold Ex
  apply Real.exp_le_exp.mpr
  have := mul_le_mul_of_nonneg_left hab hl.le
  linarith

lemma continuous_Ex (X : ℕ) : Continuous (Ex X) := by unfold Ex; fun_prop

lemma psiW_nonneg (X : ℕ) (A B w : ℝ) : 0 ≤ psiW X A B w := by
  unfold psiW; split_ifs
  · exact (Ex_pos X w).le
  · exact le_rfl

lemma psiW_le {X : ℕ} (hx : 1 < x X) {A B : ℝ} (hB : 0 < B) (w : ℝ) : psiW X A B w ≤ B := by
  unfold psiW; split_ifs with h
  · calc Ex X w ≤ Ex X (wq X B) := Ex_mono hx h.2
      _ = B := Ex_wq hx hB
  · exact hB.le

lemma psiW_supp (X : ℕ) (A B : ℝ) {w : ℝ} (hw : w ≤ wq X A) : psiW X A B w = 0 := by
  unfold psiW; rw [if_neg fun h => absurd h.1 (not_lt.mpr hw)]

lemma psiW_supp' (X : ℕ) (A B : ℝ) {w : ℝ} (hw : wq X B < w) : psiW X A B w = 0 := by
  unfold psiW; rw [if_neg fun h => absurd h.2 (not_le.mpr hw)]

lemma measurable_psiW (X : ℕ) (A B : ℝ) : Measurable (psiW X A B) := by
  unfold psiW
  exact Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
    (measurableSet_le measurable_id measurable_const)) (continuous_Ex X).measurable measurable_const

lemma bdm_psiW {X : ℕ} (hx : 1 < x X) {A B : ℝ} (hB : 0 < B) : Bdm (psiW X A B) :=
  ⟨measurable_psiW X A B, B, fun w => by
    rw [abs_of_nonneg (psiW_nonneg X A B w)]; exact psiW_le hx hB w⟩

lemma bdm_T_psiW {X : ℕ} (hx : 1 < x X) {A B : ℝ} (hB : 0 < B) :
    Bdm (fun w => w * psiW X A B w) := by
  refine ⟨measurable_id.mul (measurable_psiW X A B), (|wq X A| + |wq X B|) * B, fun w => ?_⟩
  rw [abs_mul, abs_of_nonneg (psiW_nonneg X A B w)]
  by_cases h : wq X A < w ∧ w ≤ wq X B
  · have hw : |w| ≤ |wq X A| + |wq X B| := by
      rw [abs_le]
      constructor
      · linarith [neg_abs_le (wq X A), abs_nonneg (wq X B), h.1]
      · linarith [le_abs_self (wq X B), abs_nonneg (wq X A), h.2]
    exact mul_le_mul hw (psiW_le hx hB w) (psiW_nonneg X A B w) (by positivity)
  · have : psiW X A B w = 0 := by unfold psiW; rw [if_neg h]
    rw [this, mul_zero]
    positivity

lemma integral_Ex {X : ℕ} (hx : 1 < x X) (a b : ℝ) :
    ∫ w in a..b, Ex X w = 336 / Real.log (x X) * (Ex X b - Ex X a) := by
  have hl : 0 < Real.log (x X) := Real.log_pos hx
  have hd : ∀ w ∈ uIcc a b, HasDerivAt (fun w => 336 / Real.log (x X) * Ex X w) (Ex X w) w := by
    intro w _
    have h1 : HasDerivAt (fun w : ℝ => Real.log (x X) * w / 336) (Real.log (x X) / 336) w := by
      have := ((hasDerivAt_id w).const_mul (Real.log (x X))).div_const 336
      simpa using this
    have h2 := (h1.exp).const_mul (336 / Real.log (x X))
    have e : 336 / Real.log (x X) * (Real.exp (Real.log (x X) * w / 336) *
        (Real.log (x X) / 336)) = Ex X w := by
      unfold Ex; field_simp
    rw [e] at h2
    exact h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_Ex X).intervalIntegrable a b)]
  ring

/-- One average of the window profile. -/
lemma u_psiW_le {X : ℕ} (hx : 1 < x X) {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) (v : ℝ) :
    Mg one (psiW X A B) v ≤ 336 / Real.log (x X) * (B - A) *
      (Fk 0 (wq X B - v) - Fk 0 (wq X A - 1 - v)) := by
  have hl : 0 < Real.log (x X) := Real.log_pos hx
  have hB : 0 < B := hA.trans_le hAB
  have hw := wq_mono hx hA hAB
  have hC : 0 ≤ 336 / Real.log (x X) * (B - A) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hAB)
  simp only [Fk_zero]
  have hzero : ∀ (hz : ∀ s ∈ Icc (0 : ℝ) 1, psiW X A B (v + s) = 0), Mg one (psiW X A B) v = 0 := by
    intro hz
    unfold Mg
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => by
      rw [uIcc_of_le zero_le_one] at hs
      show one s * psiW X A B (v + s) = 0
      rw [hz s hs, mul_zero]]
    simp
  rcases le_or_gt v (wq X A - 1) with h1 | h1
  · rw [hzero fun s hs => psiW_supp X A B (by linarith [hs.2]), if_pos (by linarith),
      if_pos (by linarith)]
    simp
  rcases lt_or_ge (wq X B) v with h2 | h2
  · rw [hzero fun s hs => psiW_supp' X A B (by linarith [hs.1]), if_neg (by linarith),
      if_neg (by linarith)]
    simp
  rw [if_pos (by linarith), if_neg (by linarith), sub_zero, mul_one]
  have e1 : Mg one (psiW X A B) v = ∫ w in v..v + 1, psiW X A B w := by
    unfold Mg
    have := intervalIntegral.integral_comp_add_left (a := 0) (b := 1) (psiW X A B) v
    rw [add_zero] at this
    rw [← this]
    exact intervalIntegral.integral_congr fun s _ => one_mul _
  have e2 : psiW X A B = (Ioc (wq X A) (wq X B)).indicator (Ex X) := by
    funext w
    unfold psiW
    by_cases h : wq X A < w ∧ w ≤ wq X B
    · rw [if_pos h, indicator_of_mem (show w ∈ Ioc (wq X A) (wq X B) from h)]
    · rw [if_neg h, indicator_of_notMem (show w ∉ Ioc (wq X A) (wq X B) from h)]
  have hint : IntegrableOn (Ex X) (Ioc (wq X A) (wq X B)) :=
    ((continuous_Ex X).intervalIntegrable _ _).1
  rw [e1, intervalIntegral.integral_of_le (by linarith), e2,
    setIntegral_indicator measurableSet_Ioc]
  calc ∫ w in Ioc v (v + 1) ∩ Ioc (wq X A) (wq X B), Ex X w
      ≤ ∫ w in Ioc (wq X A) (wq X B), Ex X w := by
        refine setIntegral_mono_set hint ?_ ?_
        · exact Filter.Eventually.of_forall fun w => (Ex_pos X w).le
        · exact Filter.Eventually.of_forall fun w hw => hw.2
    _ = 336 / Real.log (x X) * (B - A) := by
        rw [← intervalIntegral.integral_of_le hw, integral_Ex hx, Ex_wq hx hB, Ex_wq hx hA]

end Ds2Am

end

end Goldbach

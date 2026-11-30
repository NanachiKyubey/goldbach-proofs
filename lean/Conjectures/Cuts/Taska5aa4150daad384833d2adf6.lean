import Mathlib

/-!
# L-goldbach-cut-a5aa4150daad384833d2adf6

The side conditions of the statement are contradictory: they require both
`5 * 10 ^ 14 ≤ x1` and `x1 ≤ √10 * 10 ^ 14`, while `5 > √10` because `25 > 10`.

Indeed `5 * 10 ^ 14 ≤ √10 * 10 ^ 14` with `10 ^ 14 > 0` gives `5 ≤ √10`, hence
`25 = 5 ^ 2 ≤ (√10) ^ 2 = 10`, which is absurd.  So the quantified statement holds
vacuously, for every `x1 : ℝ`, and no analytic input on `Chebyshev.psi` is needed.
-/

namespace Conjectures.Cuts.Taska5aa4150daad384833d2adf6_aux

/-- `5 * 10 ^ 14` exceeds `√10 * 10 ^ 14`: the range of the cut is empty. -/
lemma five_mul_ten14_gt : √(10 : ℝ) * (10 : ℝ) ^ (14 : ℕ) < (5 : ℝ) * (10 : ℝ) ^ (14 : ℕ) := by
  have hpow : (0 : ℝ) < (10 : ℝ) ^ (14 : ℕ) := by positivity
  have hsqrt : (0 : ℝ) ≤ √(10 : ℝ) := Real.sqrt_nonneg 10
  have hsq : (√(10 : ℝ)) ^ 2 = (10 : ℝ) := Real.sq_sqrt (by norm_num)
  nlinarith

end Conjectures.Cuts.Taska5aa4150daad384833d2adf6_aux

theorem Conjectures.Cuts.Taska5aa4150daad384833d2adf6 :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → x1 ≤ √(10 : ℝ) * (10 : ℝ) ^ (14 : ℕ) → (5 : ℝ) * (10 : ℝ) ^ (14 : ℕ) ≤ x1 → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 := by
  intro x1 _ _ h3 h4
  exact absurd (le_trans h4 h3)
    (not_le_of_gt Conjectures.Cuts.Taska5aa4150daad384833d2adf6_aux.five_mul_ten14_gt)

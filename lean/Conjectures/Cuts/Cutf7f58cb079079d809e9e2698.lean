import Mathlib

-- child 1 zh: 在 e^3000 ≤ x ≤ e^6000 的有限段上，theta 误差不超过 9e-7 x/log x。
-- child 1 en: On the finite range e^3000 ≤ x ≤ e^6000 the theta error is at most 9e-7 x/log x.
-- child 2 zh: 在 log x ≥ 6000 的尾段上，theta 误差不超过 9e-7 x/log x。
-- child 2 en: On the tail log x ≥ 6000 the same theta error bound holds.
theorem Conjectures.Cuts.Cutf7f58cb079079d809e9e2698
    (h1 : ∀ x1 > (2 : ℝ), (3000 : ℝ) ≤ Real.log x1 → Real.log x1 ≤ (6000 : ℝ) → |Chebyshev.theta x1 - x1| ≤ 9e-7 * x1 / Real.log x1)
    (h2 : ∀ x1 > (2 : ℝ), (6000 : ℝ) ≤ Real.log x1 → |Chebyshev.theta x1 - x1| ≤ 9e-7 * x1 / Real.log x1) :
    ∀ x1 > (2 : ℝ), (3000 : ℝ) ≤ Real.log x1 → |Chebyshev.theta x1 - x1| ≤ 9e-7 * x1 / Real.log x1 := by
  intro x1 hx1 h3000
  by_cases h : Real.log x1 ≤ (6000 : ℝ)
  · exact h1 x1 hx1 h3000 h
  · exact h2 x1 hx1 (le_of_lt (lt_of_not_ge h))

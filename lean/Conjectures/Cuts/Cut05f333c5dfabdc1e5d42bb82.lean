import Mathlib

-- child 1 zh: 在 log x ≤ 9·log 10 的范围内，theta 的显式误差界成立。
-- child 1 en: Up to the bound log x at most nine log ten the explicit theta error bound holds.
-- child 2 zh: 在更大的范围内同一边界成立。
-- child 2 en: Beyond that bound the same explicit theta error bound holds.

theorem Conjectures.Cuts.Cut05f333c5dfabdc1e5d42bb82
    (h0 : ∀ x1 > (2 : ℝ), (3000 : ℝ) ≤ Real.log x1 → (x1 ≤ (10 : ℝ) ^ (9 : ℕ)) → |Chebyshev.theta x1 - x1| ≤ 9e-7 * x1 / Real.log x1)
    (h2 : ∀ x1 > (2 : ℝ), (3000 : ℝ) ≤ Real.log x1 → ((10 : ℝ) ^ (9 : ℕ) < x1) → |Chebyshev.theta x1 - x1| ≤ 9e-7 * x1 / Real.log x1) :
    (∀ x1 > (2 : ℝ), (3000 : ℝ) ≤ Real.log x1 → |Chebyshev.theta x1 - x1| ≤ 9e-7 * x1 / Real.log x1) := by
  intro x1 hx1 hlog
  by_cases h : x1 ≤ (10 : ℝ) ^ (9 : ℕ)
  · exact h0 x1 hx1 hlog h
  · exact h2 x1 hx1 hlog (lt_of_not_ge h)

import Mathlib

-- child 1 zh: 有界段 exp 1500 ≤ x ≤ exp 3000 上的 θ 显式误差界。
-- child 1 en: The explicit theta error bound on the bounded range exp 1500 <= x <= exp 3000.
-- child 2 zh: 尾部 x > exp 3000 上的同一误差界。
-- child 2 en: The same error bound on the tail x > exp 3000.

theorem Conjectures.Cuts.Cut67d87b648f7208c3697bff30
    (h1 : ∀ (x1 : ℝ), Real.exp (1500 : ℝ) ≤ x1 → x1 ≤ Real.exp (3000 : ℝ) → |Chebyshev.theta x1 - x1| ≤ (1 / 1000000 : ℝ) * x1 / Real.log x1)
    (h2 : ∀ (x1 : ℝ), Real.exp (3000 : ℝ) < x1 → |Chebyshev.theta x1 - x1| ≤ (1 / 1000000 : ℝ) * x1 / Real.log x1) :
    (∀ (x1 : ℝ), Real.exp (1500 : ℝ) ≤ x1 → |Chebyshev.theta x1 - x1| ≤ (1 / 1000000 : ℝ) * x1 / Real.log x1) := by
  intro x h1500
  by_cases hcut : x ≤ Real.exp (3000 : ℝ)
  · exact h1 x h1500 hcut
  · exact h2 x (lt_of_not_ge hcut)

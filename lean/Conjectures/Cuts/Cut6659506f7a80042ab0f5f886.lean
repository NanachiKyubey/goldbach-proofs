import Mathlib

-- child 1 zh: 对数高度 1500 至 3000 的中段（x ≥ e^1500）上，θ 函数的显式误差上界成立。
-- child 1 en: The explicit theta error bound holds on the middle log-height band 1500 <= log x <= 3000 with x >= e^1500.
-- child 2 zh: 对数高度 3000 及以上的高段（x ≥ e^1500）上，同一显式误差上界成立。
-- child 2 en: The same explicit theta error bound holds on the high log-height band log x >= 3000 with x >= e^1500.

theorem Conjectures.Cuts.Cut6659506f7a80042ab0f5f886
    (h1 : ∀ (x1 : ℝ), Real.exp (1500 : ℝ) ≤ x1 → Real.log x1 ≤ (3000 : ℝ) → |Chebyshev.theta x1 - x1| ≤ (1 / 1000000 : ℝ) * x1 / Real.log x1)
    (h2 : ∀ (x1 : ℝ), Real.exp (1500 : ℝ) ≤ x1 → (3000 : ℝ) ≤ Real.log x1 → |Chebyshev.theta x1 - x1| ≤ (1 / 1000000 : ℝ) * x1 / Real.log x1) :
    (∀ (x1 : ℝ), Real.exp (1500 : ℝ) ≤ x1 → |Chebyshev.theta x1 - x1| ≤ (1 / 1000000 : ℝ) * x1 / Real.log x1) := by
  intro x1 hx
  by_cases h : Real.log x1 ≤ (3000 : ℝ)
  · exact h1 x1 hx h
  · exact h2 x1 hx (le_of_lt (lt_of_not_ge h))

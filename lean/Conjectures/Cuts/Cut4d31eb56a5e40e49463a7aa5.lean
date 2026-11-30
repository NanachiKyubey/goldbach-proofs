import Mathlib

-- child 1 zh: 有界段 10^19 < x ≤ 10^20 上的 theta 上差界。
-- child 1 en: The upper Chebyshev theta error bound on the bounded range 10^19 < x <= 10^20.
-- child 2 zh: 尾部 x > 10^20 上的同一上差界。
-- child 2 en: The same upper error bound on the tail x > 10^20.

theorem Conjectures.Cuts.Cut4d31eb56a5e40e49463a7aa5
    (h1 : ∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (20 : ℕ) → Chebyshev.theta x1 - x1 ≤ 1e-6 * x1 / Real.log x1)
    (h2 : ∀ (x1 : ℝ), (10 : ℝ) ^ (20 : ℕ) < x1 → Chebyshev.theta x1 - x1 ≤ 1e-6 * x1 / Real.log x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) < x1 → Chebyshev.theta x1 - x1 ≤ 1e-6 * x1 / Real.log x1) := by
  intro x h19
  by_cases hcut : x ≤ (10 : ℝ) ^ (20 : ℕ)
  · exact h1 x h19 hcut
  · exact h2 x (lt_of_not_ge hcut)

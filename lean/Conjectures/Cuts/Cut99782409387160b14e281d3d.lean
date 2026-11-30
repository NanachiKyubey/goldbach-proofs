import Mathlib

-- child 1 zh: 有界段 10^20 < x ≤ 10^22 上的 theta 上差界。
-- child 1 en: The upper theta error bound on the bounded range 10^20 < x <= 10^22.
-- child 2 zh: 尾部 x > 10^22 上的同一上差界。
-- child 2 en: The same upper error bound on the tail x > 10^22.

theorem Conjectures.Cuts.Cut99782409387160b14e281d3d
    (h1 : ∀ (x1 : ℝ), (10 : ℝ) ^ (20 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (22 : ℕ) → Chebyshev.theta x1 - x1 ≤ 1e-6 * x1 / Real.log x1)
    (h2 : ∀ (x1 : ℝ), (10 : ℝ) ^ (22 : ℕ) < x1 → Chebyshev.theta x1 - x1 ≤ 1e-6 * x1 / Real.log x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (20 : ℕ) < x1 → Chebyshev.theta x1 - x1 ≤ 1e-6 * x1 / Real.log x1) := by
  intro x h20
  by_cases hcut : x ≤ (10 : ℝ) ^ (22 : ℕ)
  · exact h1 x h20 hcut
  · exact h2 x (lt_of_not_ge hcut)

import Mathlib

-- child 1 zh: 左半 10^19 < x ≤ 3·10^19 上的 theta 上差界。
-- child 1 en: The upper theta error bound on the left block 10^19 < x <= 3*10^19.
-- child 2 zh: 右半 3·10^19 < x ≤ 10^20 上的同一上差界。
-- child 2 en: The same upper error bound on the right block 3*10^19 < x <= 10^20.

theorem Conjectures.Cuts.Cut980cc940d7cc6320f36a2f0d
    (h1 : ∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) < x1 → x1 ≤ (3 : ℝ) * (10 : ℝ) ^ (19 : ℕ) → Chebyshev.theta x1 - x1 ≤ 1e-6 * x1 / Real.log x1)
    (h2 : ∀ (x1 : ℝ), (3 : ℝ) * (10 : ℝ) ^ (19 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (20 : ℕ) → Chebyshev.theta x1 - x1 ≤ 1e-6 * x1 / Real.log x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (20 : ℕ) → Chebyshev.theta x1 - x1 ≤ 1e-6 * x1 / Real.log x1) := by
  intro x h19 h20
  by_cases hcut : x ≤ (3 : ℝ) * (10 : ℝ) ^ (19 : ℕ)
  · exact h1 x h19 hcut
  · exact h2 x (lt_of_not_ge hcut) h20

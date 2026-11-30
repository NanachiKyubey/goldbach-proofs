import Mathlib

-- child 1 zh: 左半 10^12 ≤ x ≤ 3·10^12 上的双侧 psi 误差界。
-- child 1 en: Two-sided psi error bound on the left half 10^12 <= x <= 3*10^12.
-- child 2 zh: 右半 3·10^12 < x ≤ 10^13 上的同一双侧界。
-- child 2 en: The same two-sided bound on the right half 3*10^12 < x <= 10^13.

theorem Conjectures.Cuts.Cut71a382eaf335480e7389e83d
    (h1 : ∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) ≤ x1 → x1 ≤ (3 : ℝ) * (10 : ℝ) ^ (12 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1)
    (h2 : ∀ (x1 : ℝ), (3 : ℝ) * (10 : ℝ) ^ (12 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (13 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (13 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x h12 h13
  by_cases hcut : x ≤ (3 : ℝ) * (10 : ℝ) ^ (12 : ℕ)
  · exact h1 x h12 hcut
  · exact h2 x (lt_of_not_ge hcut) h13

import Mathlib

-- child 1 zh: 前半区间 10^10 ≤ x ≤ 10^15 上的单侧 ψ 误差上界。
-- child 1 en: The one-sided Chebyshev psi error bound on the first half 10^10 <= x <= 10^15.
-- child 2 zh: 后半区间 10^15 < x ≤ 10^19 上的同一上界。
-- child 2 en: The same one-sided bound on the second half 10^15 < x <= 10^19.

theorem Conjectures.Cuts.Cutd1533440d54b51babd3089b7
    (h1 : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (h2 : ∀ (x1 : ℝ), (10 : ℝ) ^ (15 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) := by
  intro x h10 h19
  by_cases hcut : x ≤ (10 : ℝ) ^ (15 : ℕ)
  · exact h1 x h10 hcut
  · exact h2 x (lt_of_not_ge hcut) h19

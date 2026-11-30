import Mathlib

-- child 1 zh: 左半 [10^13, 10^14] 上的双侧 ψ 误差界。
-- child 1 en: Two-sided psi error bound on the left half [10^13, 10^14].
-- child 2 zh: 右半 (10^14, 10^15] 上的同一双侧界。
-- child 2 en: The same two-sided bound on the right half (10^14, 10^15].

theorem Conjectures.Cuts.Cutd92ecffcaaa381e058a72648
    (h1 : ∀ (x1 : ℝ), (10 : ℝ) ^ (13 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (14 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1)
    (h2 : ∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (13 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x h13 h15
  by_cases hcut : x ≤ (10 : ℝ) ^ (14 : ℕ)
  · exact h1 x h13 hcut
  · exact h2 x (lt_of_not_ge hcut) h15

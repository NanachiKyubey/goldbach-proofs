import Mathlib

-- child 1 zh: 在低段 10^6 ≤ x ≤ 10^8 上证明同一个单侧上界。
-- child 1 en: Prove the same one-sided upper bound on the low range 10^6 ≤ x ≤ 10^8.
-- child 2 zh: 在高段 10^8 < x ≤ 10^10 上证明同一个单侧上界。
-- child 2 en: Prove the same one-sided upper bound on the high range 10^8 < x ≤ 10^10.

theorem Conjectures.Cuts.Cut0076ac40c2c13a9f771af960
    (h1 : ∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (8 : ℕ) →
      Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (h2 : ∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) →
      Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) →
      Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) := by
  intro x1 h6 h10
  by_cases hcut : x1 ≤ (10 : ℝ) ^ (8 : ℕ)
  · exact h1 x1 h6 hcut
  · exact h2 x1 (lt_of_not_ge hcut) h10

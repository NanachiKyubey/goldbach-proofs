import Mathlib

-- child 1 zh: 区间 [10^14, 10^15] 上 psi 的显式上界成立。
-- child 1 en: On the range from ten to the fourteenth up to ten to the fifteenth the explicit psi upper bound holds.
-- child 2 zh: 区间 (10^15, 10^16] 上同一上界成立。
-- child 2 en: On the range from ten to the fifteenth up to ten to the sixteenth the same upper bound holds.

theorem Conjectures.Cuts.Cut325c46a6d833e147d66049ee
    (h0 : ∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (16 : ℕ) → (x1 ≤ (10 : ℝ) ^ (15 : ℕ)) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (h2 : ∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (16 : ℕ) → ((10 : ℝ) ^ (15 : ℕ) < x1) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (16 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) := by
  intro x1 h14 h16
  by_cases h : x1 ≤ (10 : ℝ) ^ (15 : ℕ)
  · exact h0 x1 h14 h16 h
  · exact h2 x1 h14 h16 (lt_of_not_ge h)

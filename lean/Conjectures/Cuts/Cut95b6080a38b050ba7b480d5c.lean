import Mathlib

-- child 1 zh: 区间 [10^8, 5·10^8] 上 psi 的显式上界成立。
-- child 1 en: On the range from ten to the eighth up to five times ten to the eighth the explicit psi bound holds.
-- child 2 zh: 区间 (5·10^8, 10^9] 上同一上界成立。
-- child 2 en: On the range from five times ten to the eighth up to ten to the ninth the same bound holds.

theorem Conjectures.Cuts.Cut95b6080a38b050ba7b480d5c
    (h0 : ∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (9 : ℕ) → (x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (8 : ℕ)) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (h2 : ∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (9 : ℕ) → ((5 : ℝ) * (10 : ℝ) ^ (8 : ℕ) < x1) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (9 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) := by
  intro x1 h8 h9
  by_cases h : x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (8 : ℕ)
  · exact h0 x1 h8 h9 h
  · exact h2 x1 h8 h9 (lt_of_not_ge h)

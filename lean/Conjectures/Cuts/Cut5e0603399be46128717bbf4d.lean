import Mathlib

-- child 1 zh: 区间 [10^14, 5·10^14] 上 psi 的显式误差界成立。
-- child 1 en: On the range from ten to the fourteenth up to five times ten to the fourteenth the explicit psi bound holds.
-- child 2 zh: 区间 (5·10^14, 10^15] 上同一边界成立。
-- child 2 en: On the range from five times ten to the fourteenth up to ten to the fifteenth the same bound holds.

theorem Conjectures.Cuts.Cut5e0603399be46128717bbf4d
    (h0 : ∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → (x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (14 : ℕ)) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1)
    (h2 : ∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → ((5 : ℝ) * (10 : ℝ) ^ (14 : ℕ) < x1) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x1 h14 h15
  by_cases h : x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (14 : ℕ)
  · exact h0 x1 h14 h15 h
  · exact h2 x1 h14 h15 (lt_of_not_ge h)

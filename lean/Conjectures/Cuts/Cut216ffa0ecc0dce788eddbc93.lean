import Mathlib

-- child 1 zh: 区间 [5·10^8, 7·10^8] 上 psi 的显式误差界与非负性成立。
-- child 1 en: On the range from five to seven times ten to the eighth the explicit psi bound and nonnegativity hold.
-- child 2 zh: 区间 (7·10^8, 10^9] 上同样成立。
-- child 2 en: On the range from seven times ten to the eighth up to ten to the ninth the same holds.

theorem Conjectures.Cuts.Cut216ffa0ecc0dce788eddbc93
    (h0 : ∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (9 : ℕ) → (5 : ℝ) * (10 : ℝ) ^ (8 : ℕ) ≤ x1 → (x1 ≤ (7 : ℝ) * (10 : ℝ) ^ (8 : ℕ)) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1)
    (h2 : ∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (9 : ℕ) → (5 : ℝ) * (10 : ℝ) ^ (8 : ℕ) ≤ x1 → ((7 : ℝ) * (10 : ℝ) ^ (8 : ℕ) < x1) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (9 : ℕ) → (5 : ℝ) * (10 : ℝ) ^ (8 : ℕ) ≤ x1 → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1) := by
  intro x1 h8 h9 h5
  by_cases h : x1 ≤ (7 : ℝ) * (10 : ℝ) ^ (8 : ℕ)
  · exact h0 x1 h8 h9 h5 h
  · exact h2 x1 h8 h9 h5 (lt_of_not_ge h)

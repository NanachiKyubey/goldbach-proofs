import Mathlib

-- child 1 zh: 参数不超过十的十二次方时，psi 的显式误差界与非负性同时成立。
-- child 1 en: Up to ten to the twelfth the explicit psi error bound and nonnegativity both hold.
-- child 2 zh: 参数在十的十二到十五次方之间时同样成立。
-- child 2 en: Between ten to the twelfth and ten to the fifteenth the same holds.

theorem Conjectures.Cuts.Cutfaed4ddfdb4448401301c8a1
    (h0 : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → (x1 ≤ (10 : ℝ) ^ (12 : ℕ)) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1)
    (h2 : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → ((10 : ℝ) ^ (12 : ℕ) < x1) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1) := by
  intro x1 h10 h15
  by_cases h : x1 ≤ (10 : ℝ) ^ (12 : ℕ)
  · exact h0 x1 h10 h15 h
  · exact h2 x1 h10 h15 (lt_of_not_ge h)

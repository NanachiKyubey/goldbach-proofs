import Mathlib

-- child 1 zh: 参数不超过十的十八次方时，psi 的显式上界成立。
-- child 1 en: Up to ten to the eighteenth the explicit psi upper bound holds.
-- child 2 zh: 参数在十的十八到十九次方之间时同一边界成立。
-- child 2 en: Between ten to the eighteenth and ten to the nineteenth the same bound holds.

theorem Conjectures.Cuts.Cuta140dd7ff83561895718af1c
    (h0 : ∀ (x1 : ℝ), (10 : ℝ) ^ (17 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → (x1 ≤ (10 : ℝ) ^ (18 : ℕ)) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (h2 : ∀ (x1 : ℝ), (10 : ℝ) ^ (17 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → ((10 : ℝ) ^ (18 : ℕ) < x1) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (17 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) := by
  intro x1 h17 h19
  by_cases h : x1 ≤ (10 : ℝ) ^ (18 : ℕ)
  · exact h0 x1 h17 h19 h
  · exact h2 x1 h17 h19 (lt_of_not_ge h)

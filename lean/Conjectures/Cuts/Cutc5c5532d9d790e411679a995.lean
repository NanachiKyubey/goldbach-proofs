import Mathlib

-- child 1 zh: Büthe 下界的低段 [10^10, 10^15]。
-- child 1 en: The lower Büthe bound on the low range [10^10, 10^15].
-- child 2 zh: Büthe 下界的高段 [10^15, 10^19]。
-- child 2 en: The lower Büthe bound on the high range [10^15, 10^19].
theorem Conjectures.Cuts.Cutc5c5532d9d790e411679a995
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (15 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1)
    : (∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1) := by
  intro x hx hx'
  by_cases hcut : x ≤ (10 : ℝ) ^ (15 : ℕ)
  · exact h₁ x hx hcut
  · exact h₂ x (le_of_lt (lt_of_not_ge hcut)) hx'

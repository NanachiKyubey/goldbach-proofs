import Mathlib

theorem Conjectures.Cuts.Cut02963b340bb389ae09a536cf
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (16 : ℕ) ≤ x1 → x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (17 : ℕ) → x1 - Chebyshev.psi x1 ≤ 0.94 * √x1) (h₂ : ∀ (x1 : ℝ), (5 : ℝ) * (10 : ℝ) ^ (17 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → x1 - Chebyshev.psi x1 ≤ 0.94 * √x1) :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (16 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → x1 - Chebyshev.psi x1 ≤ 0.94 * √x1 := by
  intro x ha hb
  by_cases hx : x ≤ (5 : ℝ) * (10 : ℝ) ^ (17 : ℕ)
  · exact h₁ x ha hx
  · exact h₂ x (le_of_lt (lt_of_not_ge hx)) hb

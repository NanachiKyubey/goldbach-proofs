import Mathlib

theorem Conjectures.Cuts.Cutf0767a6b2d3565b868d8af7b
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (11 : ℕ) ≤ x1 → x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (11 : ℕ) → x1 - Chebyshev.psi x1 ≤ 0.94 * √x1) (h₂ : ∀ (x1 : ℝ), (5 : ℝ) * (10 : ℝ) ^ (11 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) → x1 - Chebyshev.psi x1 ≤ 0.94 * √x1) :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (11 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) → x1 - Chebyshev.psi x1 ≤ 0.94 * √x1 := by
  intro x ha hb
  by_cases hx : x ≤ (5 : ℝ) * (10 : ℝ) ^ (11 : ℕ)
  · exact h₁ x ha hx
  · exact h₂ x (le_of_lt (lt_of_not_ge hx)) hb

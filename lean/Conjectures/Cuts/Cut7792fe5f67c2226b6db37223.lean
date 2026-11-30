import Mathlib

theorem Conjectures.Cuts.Cut7792fe5f67c2226b6db37223
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) ≤ x1 → x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (13 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) (h₂ : ∀ (x1 : ℝ), (5 : ℝ) * (10 : ℝ) ^ (13 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 := by
  intro x ha hb
  by_cases hx : x ≤ (5 : ℝ) * (10 : ℝ) ^ (13 : ℕ)
  · exact h₁ x ha hx
  · exact h₂ x (le_of_lt (lt_of_not_ge hx)) hb

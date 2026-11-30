import Mathlib

theorem Conjectures.Cuts.Cut011bd9ff597e9fa53f4ba41d
    (h1 : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (( (10 : ℝ) ^ (10 : ℕ) + (10 : ℝ) ^ (19 : ℕ) ) / 2) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1)
    (h2 : ∀ (x1 : ℝ), (( (10 : ℝ) ^ (10 : ℕ) + (10 : ℝ) ^ (19 : ℕ) ) / 2) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1) :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1 := by
  intro x1 hA hB
  by_cases hx : x1 ≤ (( (10 : ℝ) ^ (10 : ℕ) + (10 : ℝ) ^ (19 : ℕ) ) / 2)
  · exact h1 x1 hA hx
  · exact h2 x1 (le_of_lt (lt_of_not_ge hx)) hB

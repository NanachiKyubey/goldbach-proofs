import Mathlib

theorem Conjectures.Cuts.Cut3b6e4492a03f7f73775598ac
    (h1 : ∀ (x1 : ℝ), x1 ≤ ((10 : ℝ) ^ (11 : ℕ)) → (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) (h2 : ∀ (x1 : ℝ), ((10 : ℝ) ^ (11 : ℕ)) < x1 → (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 := by
  intro x1
  by_cases hx : x1 ≤ ((10 : ℝ) ^ (11 : ℕ))
  · exact h1 x1 hx
  · exact h2 x1 (lt_of_not_ge hx)

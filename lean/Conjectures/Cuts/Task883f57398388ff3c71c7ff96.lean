import Mathlib

theorem Conjectures.Cuts.Task883f57398388ff3c71c7ff96 : (∀ x1 ≤ (999999 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x1 hle hlo hhi
  exfalso
  have h6 : (10 : ℝ) ^ (6 : ℕ) = 1000000 := by norm_num
  rw [h6] at hlo
  linarith

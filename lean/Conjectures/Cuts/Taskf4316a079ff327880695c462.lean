import Mathlib

theorem Conjectures.Cuts.Taskf4316a079ff327880695c462 : (∀ x1 ≤ (999999 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1) := by
  intro x1 hle hge _
  norm_num at hge
  linarith

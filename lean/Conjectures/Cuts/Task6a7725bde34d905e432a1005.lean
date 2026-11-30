import Mathlib

theorem Conjectures.Cuts.Task6a7725bde34d905e432a1005 : (∀ x1 ≤ (9999999999999999999 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → Real.log x1 ≤ (3000 : ℝ) → -(875e-9 * x1 / Real.log x1) ≤ Chebyshev.psi x1 - x1) := by
  intro x hUpper hLower
  norm_num at hLower
  linarith only [hUpper, hLower]

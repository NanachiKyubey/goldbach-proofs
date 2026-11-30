import Mathlib

theorem Conjectures.Cuts.Task16ac050275df8004121cdd73 : (∀ x1 ≤ (9999999999999999999 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → Real.log x1 ≤ (3000 : ℝ) → Chebyshev.psi x1 - x1 ≤ 875e-9 * x1 / Real.log x1) := by
  intro x1 hle hge hlog
  norm_num at hge
  linarith

import Mathlib

theorem Conjectures.Cuts.Task2e4d4c1aa9340687a8ecec02 : (∀ x1 ≤ (2 : ℝ), (2 : ℝ) < x1 → (3000 : ℝ) ≤ Real.log x1 → -(9e-7 * x1 / Real.log x1) ≤ Chebyshev.theta x1 - x1) := by
  intro x1 hx1 hlt hlog
  have hle : ¬ (2 : ℝ) < x1 := not_lt_of_ge hx1
  exact False.elim (hle hlt)

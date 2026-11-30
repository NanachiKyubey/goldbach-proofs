import Mathlib

theorem Conjectures.Cuts.Taskd821522dd77d961e22b82d8e : (∀ (x1 : ℝ), (2 : ℝ) < x1 → (3000 : ℝ) ≤ Real.log x1 → (0 : ℝ) ≤ Chebyshev.theta x1 - x1 → -(9e-7 * x1 / Real.log x1) ≤ Chebyshev.theta x1 - x1) := by
  intro x1 h1 h2 h
  have hR : (0 : ℝ) ≤ 9e-7 * x1 / Real.log x1 := by positivity
  linarith

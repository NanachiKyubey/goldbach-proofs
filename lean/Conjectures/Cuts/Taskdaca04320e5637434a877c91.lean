import Mathlib

theorem Conjectures.Cuts.Taskdaca04320e5637434a877c91 : (∀ (x1 : ℝ), (10 : ℝ) ^ (9 : ℕ) ≤ x1 → x1 ≤ (2 : ℝ) * (10 : ℝ) ^ (9 : ℕ) → (0 : ℝ) ≤ Chebyshev.psi x1 - x1 → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1) := by
  intro x1 h1 h2 h
  have hR : (0 : ℝ) ≤ 0.94 * Real.sqrt x1 := by positivity
  linarith

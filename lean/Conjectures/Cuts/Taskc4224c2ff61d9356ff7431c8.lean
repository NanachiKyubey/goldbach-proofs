import Mathlib

theorem Conjectures.Cuts.Taskc4224c2ff61d9356ff7431c8 : (∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (20 : ℕ) → Chebyshev.theta x1 - x1 ≤ (0 : ℝ) → Chebyshev.theta x1 - x1 ≤ 1e-6 * x1 / Real.log x1) := by
  intro x1 h1 h2 h
  have hlog : (0 : ℝ) < Real.log x1 := Real.log_pos (by linarith)
  have hx1 : (0 : ℝ) < x1 := by linarith
  have hR : (0 : ℝ) ≤ 1e-6 * x1 / Real.log x1 := by positivity
  linarith

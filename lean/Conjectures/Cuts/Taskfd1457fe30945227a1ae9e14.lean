import Mathlib

theorem Conjectures.Cuts.Taskfd1457fe30945227a1ae9e14 : (∀ (x1 : ℝ), (0 : ℝ) < x1 → Real.log (x1 ^ (2 : ℕ)) = (2 : ℝ) * Real.log x1) := by
  intro x _
  rw [Real.log_pow]
  norm_num

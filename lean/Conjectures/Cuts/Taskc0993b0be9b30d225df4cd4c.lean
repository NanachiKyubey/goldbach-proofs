import Mathlib

theorem Conjectures.Cuts.Taskc0993b0be9b30d225df4cd4c : (∀ x1 ≤ (9999999999 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1) := by
  intro x1 hx1 hx2 _hx3
  norm_num at hx2
  linarith

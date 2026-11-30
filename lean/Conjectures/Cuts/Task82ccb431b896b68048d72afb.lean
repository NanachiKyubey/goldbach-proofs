import Mathlib
import Conjectures.JoshiAbc.HeightBridge

theorem Conjectures.Cuts.Task82ccb431b896b68048d72afb : (∀ (x1 x2 x3 x4 : ℝ), (0 : ℝ) < x2 → x1 / x2 ^ x3 ≤ Real.exp x4 → x1 ≤ x2 ^ x3 * Real.exp x4) := by
  intro S R e C hR h
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hR e)] at h
  rw [mul_comm]
  exact h

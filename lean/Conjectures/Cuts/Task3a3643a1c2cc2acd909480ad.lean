import Mathlib

/-!
Splitting a logarithmic ratio: the logarithm of a positive real divided by a positive natural
raised to a real power splits into a difference, with the exponent coming out of the logarithm.
-/

theorem Conjectures.Cuts.Task3a3643a1c2cc2acd909480ad : (∀ (x1 : ℝ) (x2 : ℕ) (x3 : ℝ), (0 : ℝ) < x1 → (0 : ℕ) < x2 → Real.log (x1 / ↑x2 ^ x3) = Real.log x1 - x3 * Real.log ↑x2) := by
  intro x1 x2 x3 hx1 hx2
  have hx2c : (0 : ℝ) < (x2 : ℝ) := by exact_mod_cast hx2
  rw [Real.log_div (ne_of_gt hx1) (Real.rpow_pos_of_pos hx2c x3).ne', Real.log_rpow hx2c]

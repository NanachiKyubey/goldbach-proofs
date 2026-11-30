import Mathlib
import Conjectures.JoshiAbc.HeightBridge

/-!
Refolding a distributed coefficient: subtracting `L` and `e * L` separately is the same as
subtracting `(1 + e) * L` at once.
-/

theorem Conjectures.Cuts.Taskaceb603e994a9937a9073a45 : (∀ (x1 x2 x3 x4 : ℝ), x1 - x2 - x3 * x2 ≤ x4 → x1 - ((1 : ℝ) + x3) * x2 ≤ x4) := by
  intro x1 x2 x3 x4 h
  have hfold : x1 - ((1 : ℝ) + x3) * x2 = x1 - x2 - x3 * x2 := by ring
  rw [hfold]
  exact h

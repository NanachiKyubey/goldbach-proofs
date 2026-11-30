import Mathlib
import Conjectures.JoshiAbc.HeightBridge

/-!
Restoring a difference: an inequality with the subtrahend on the left is the same as the
inequality with it added on the right.
-/

theorem Conjectures.Cuts.Task786b5e6e1b855f9c8a5e5a71 : (∀ (x1 x2 x3 : ℝ), x1 - x2 ≤ x3 → x1 ≤ x2 + x3) := by
  intro x1 x2 x3 h
  linarith

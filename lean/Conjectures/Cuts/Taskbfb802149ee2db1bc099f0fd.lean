import Mathlib

/-!
Halving a doubled inequality: an inequality between doubled terms yields the original one.
-/

theorem Conjectures.Cuts.Taskbfb802149ee2db1bc099f0fd : (∀ (x1 x2 x3 x4 : ℝ), (2 : ℝ) * x1 ≤ (2 : ℝ) * x2 + (2 : ℝ) * x3 * x4 → x1 ≤ x2 + x3 * x4) := by
  intro x1 x2 x3 x4 h
  linarith

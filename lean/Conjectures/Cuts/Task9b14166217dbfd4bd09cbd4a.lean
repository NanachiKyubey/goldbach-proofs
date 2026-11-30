import Mathlib

theorem Conjectures.Cuts.Task9b14166217dbfd4bd09cbd4a : (∀ (x1 x2 : ℝ), (0 : ℝ) ≤ x1 → (0 : ℝ) ≤ x2 → Max.max (x1 - x2) (0 : ℝ) ≤ x1) := by
  intro x1 x2 h1 h2
  exact max_le (by linarith) h1

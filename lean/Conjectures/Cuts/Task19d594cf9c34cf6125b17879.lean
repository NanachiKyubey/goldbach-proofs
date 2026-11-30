import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

theorem Conjectures.Cuts.Task19d594cf9c34cf6125b17879 : (∀ (x1 : ℝ), (0 : ℝ) ≤ x1 → (2 : ℝ) * x1 ≤ (3 : ℝ) * x1) := by
  intro x1 hx1
  linarith

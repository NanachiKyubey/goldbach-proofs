import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

theorem Conjectures.Cuts.Taskfde1680f0145d0d2ed92e628 :
    ∀ (x1 x2 x3 : ℝ), x1 - x2 ≤ x3 → -x3 ≤ x2 - x1 := by
  intro x1 x2 x3 h
  linarith

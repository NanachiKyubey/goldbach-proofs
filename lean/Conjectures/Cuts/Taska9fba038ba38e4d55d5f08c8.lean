import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

theorem Conjectures.Cuts.Taska9fba038ba38e4d55d5f08c8 :
    ∀ (x1 x2 : ℝ), (0 : ℝ) ≤ x1 → x1 ≤ (1 / 2 : ℝ) * x2 → x1 ≤ x2 := by
  intro x1 x2 h1 h2
  linarith

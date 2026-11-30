import Mathlib

theorem Conjectures.Cuts.Taskf29b5373530474ebe6966fbb :
    ∀ (x1 : ℕ), (7 / 4 : ℝ) * ↑x1 ≤ (2 : ℝ) * ↑x1 := by
  intro x1
  have hx : (0 : ℝ) ≤ (x1 : ℝ) := Nat.cast_nonneg x1
  linarith

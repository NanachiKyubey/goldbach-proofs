import Mathlib

theorem Conjectures.Cuts.Task3f409a0fcb71ebf4dd63eefe :
    ∀ (x1 : ℝ), (2 : ℝ) ≤ x1 → (0 : ℝ) ≤ Real.log x1 ^ (2 : ℕ) := by
  intro x1 _
  exact sq_nonneg (Real.log x1)

import Mathlib

theorem Conjectures.Cuts.Task5e15db36c9df6f0628d4127e :
    ∀ (x1 : ℕ), (1000000 : ℕ) ≤ x1 → (0 : ℝ) ≤ Real.log ↑x1 ^ (2 : ℕ) := by
  intro x1 _
  exact sq_nonneg (Real.log (x1 : ℝ))

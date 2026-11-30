import Mathlib

theorem Conjectures.Cuts.Taskc53e6095981136bd78395058 : (∀ (x1 x2 : ℕ) (x3 : Fin (6 : ℕ) → ℕ), x1 + x2 + ∑ x4 : Fin (6 : ℕ), (2 : ℕ) ^ (x3 x4 + (1 : ℕ)) = x2 + x1 + ∑ x4 : Fin (6 : ℕ), (2 : ℕ) ^ (x3 x4 + (1 : ℕ))) := by
  intro x1 x2 x3
  rw [add_comm x1 x2]

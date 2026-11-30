import Mathlib.Data.Fintype.BigOperators

theorem Conjectures.Cuts.Task631eb2e2f05d17df117e0858 : (∀ (x1 x2 : ℕ) (x3 : Fin (5 : ℕ) → ℕ), x1 + x2 + ∑ x4 : Fin (5 : ℕ), (2 : ℕ) ^ (x3 x4 + (1 : ℕ)) = x2 + x1 + ∑ x4 : Fin (5 : ℕ), (2 : ℕ) ^ (x3 x4 + (1 : ℕ))) := by
  intro x1 x2 x3
  rw [Nat.add_comm x1 x2]

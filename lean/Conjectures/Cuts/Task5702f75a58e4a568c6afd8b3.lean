import Mathlib

theorem Conjectures.Cuts.Task5702f75a58e4a568c6afd8b3 : (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → x2 ≤ (1000000 : ℕ) → x2 % (32 : ℕ) = (18 : ℕ) → ∃ (x7 : ℕ) (x8 : ℕ), Nat.Prime x7 ∧ Nat.Prime x8 ∧ ∃ (x9 : Fin (6 : ℕ) → ℕ), x2 = x7 + x8 + ∑ x10 : Fin (6 : ℕ), (2 : ℕ) ^ (x9 x10 + (1 : ℕ))) := by
  exact ⟨1000001, fun x2 hx1 _ hle _ => by omega⟩

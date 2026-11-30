import Mathlib

theorem Conjectures.Cuts.Task6362990f89f6af48391148a0 : (∀ (x1 : ℕ), (∃ (x2 : ℕ) (x3 : ℕ) (x4 : Fin (6 : ℕ) → ℕ), Nat.Prime x2 ∧ Nat.Prime x3 ∧ x1 = x2 + x3 + ∑ x5 : Fin (6 : ℕ), (2 : ℕ) ^ (x4 x5 + (1 : ℕ))) → ∃ (x3 : ℕ) (x4 : ℕ), Nat.Prime x3 ∧ Nat.Prime x4 ∧ x3 ≤ x4 ∧ ∃ (x5 : Fin (6 : ℕ) → ℕ), x1 = x3 + x4 + ∑ x6 : Fin (6 : ℕ), (2 : ℕ) ^ (x5 x6 + (1 : ℕ))) := by
  intro x1 h
  obtain ⟨x2, x3, x4, hp, hq, heq⟩ := h
  rcases le_total x2 x3 with hle | hle
  · exact ⟨x2, x3, hp, hq, hle, x4, heq⟩
  · exact ⟨x3, x2, hq, hp, hle, x4, by omega⟩

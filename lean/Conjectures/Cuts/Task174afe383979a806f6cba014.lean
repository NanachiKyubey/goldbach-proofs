import Mathlib

theorem Conjectures.Cuts.Task174afe383979a806f6cba014 :
    ∃ (x1 : ℕ), ∀ x2 ≥ x1, x2 ≤ (1000000 : ℕ) → Even x2 → (∃ (x6 : ℕ), x2 = (4 : ℕ) * x6 + (2 : ℕ)) → ∃ (x7 : ℕ) (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x7 ∧ ((2 : ℕ) ^ x7) ^ (2 : ℕ) ≤ x2 ∧ Nat.Prime x8 ∧ Nat.Prime x9 ∧ x2 = x8 + x9 + (2 : ℕ) ^ x7 ∧ x8 + x9 ≤ (3 : ℕ) * x8 ∧ (3 : ℕ) * x8 ≤ (2 : ℕ) * (x8 + x9) := by
  refine ⟨1000001, ?_⟩
  intro x2 h1 h2
  exfalso
  omega

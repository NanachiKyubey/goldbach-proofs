import Mathlib

theorem Conjectures.Cuts.Task31fd5d76cade02c40656f002 :
    ∃ (x1 : ℕ), ∀ x2 ≥ x1, (1000000 : ℕ) < x2 → x2 ≤ (1000000000 : ℕ) → Even x2 → (∃ (x7 : ℕ), x2 = (4 : ℕ) * x7 + (2 : ℕ)) → ∃ (x8 : ℕ) (x9 : ℕ) (x10 : ℕ), (1 : ℕ) ≤ x8 ∧ ((2 : ℕ) ^ x8) ^ (2 : ℕ) ≤ x2 ∧ Nat.Prime x9 ∧ Nat.Prime x10 ∧ x2 = x9 + x10 + (2 : ℕ) ^ x8 ∧ x9 + x10 ≤ (3 : ℕ) * x9 ∧ (3 : ℕ) * x9 ≤ (2 : ℕ) * (x9 + x10) := by
  refine ⟨1000000001, ?_⟩
  intro x2 hx2 _ hle _ _
  omega

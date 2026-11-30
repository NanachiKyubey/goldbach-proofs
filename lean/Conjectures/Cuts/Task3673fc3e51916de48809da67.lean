import Mathlib

theorem Conjectures.Cuts.Task3673fc3e51916de48809da67 : (∀ x1 ≤ (1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x4 ⊆ Finset.range x1, (2 : ℕ) ≤ x4.card → ∃ (x7 : ℝ), (0 : ℝ) < x7 ∧ ∀ (x8 : ℕ), ↑{x9 ∈ {x9 ∈ Finset.Ico (x1 ^ x8) (x1 ^ (x8 + (1 : ℕ))) | ((x1.digits x9).all fun (x10 : ℕ) => Decidable.decide (x10 ∈ x4)) = Bool.true} | Even x9 ∧ ∀ x10 ∈ Finset.range (x9 + (1 : ℕ)), ¬(Nat.Prime x10 ∧ Nat.Prime (x9 - x10))}.card ≤ x7 * √↑x4.card ^ x8) := by
  intro x1 h1 h2
  omega

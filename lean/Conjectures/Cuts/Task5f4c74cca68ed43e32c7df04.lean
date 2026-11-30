import Mathlib

theorem Conjectures.Cuts.Task5f4c74cca68ed43e32c7df04 : (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 ≤ (1000000 : ℕ) → Even x2 → x2 % (6 : ℕ) = (0 : ℕ) → ∃ (x7 : ℕ) (x8 : ℕ), Nat.Prime x7 ∧ Nat.Prime x8 ∧ (3 : ℕ) * x7 ≤ (2 : ℕ) * x2 ∧ (2 : ℕ) * x2 ≤ (6 : ℕ) * x7 ∧ |(↑x7 : ℤ) + (↑x8 : ℤ) - (↑x2 : ℤ)| ≤ (2 : ℤ)) := by
  refine ⟨1000001, ?_⟩
  intro x2 h1 h2 h3 h4
  omega

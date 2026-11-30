import Mathlib

theorem Conjectures.Cuts.Task850c5c6ca5c66e88662bff84 : (∀ x1 ≤ (0 : ℝ), (0 : ℝ) < x1 → x1 ≤ (1 / 2 : ℝ) → ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → Even x6 → (0 : ℕ) < {x9 ∈ (Finset.range (x6 + (1 : ℕ))).product (Fintype.piFinset fun (x9 : Fin (6 : ℕ)) => Finset.range (x6 + (1 : ℕ))) | Nat.Prime x9.1 ∧ Nat.Prime (x6 - (x9.1 + ∑ x10 : Fin (6 : ℕ), (2 : ℕ) ^ (x9.2 x10 + (1 : ℕ)))) ∧ (↑(∑ x10 : Fin (6 : ℕ), (2 : ℕ) ^ (x9.2 x10 + (1 : ℕ))) : ℝ) ≤ (↑x6 : ℝ) ^ x1}.card) := by
  intro exponent hUpper hPositive
  exact (not_lt_of_ge hUpper hPositive).elim

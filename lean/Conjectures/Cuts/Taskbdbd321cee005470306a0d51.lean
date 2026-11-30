import Mathlib

theorem Conjectures.Cuts.Taskbdbd321cee005470306a0d51 : (∀ x1 ≤ (0 : ℝ), (0 : ℝ) < x1 → ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → ↑{x7 ∈ Finset.Ioc (x5 + x5 / (2 : ℕ)) ((2 : ℕ) * x5) | (4 : ℕ) ≤ x7 ∧ Even x7 ∧ ¬∃ x8 ∈ Finset.range (x7 + (1 : ℕ)), Nat.Prime x8 ∧ Nat.Prime (x7 - x8)}.card ≤ x1 * √↑x5) := by
  intro c hUpper hPositive
  exact (not_lt_of_ge hUpper hPositive).elim

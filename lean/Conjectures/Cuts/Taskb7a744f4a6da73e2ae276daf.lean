import Mathlib

theorem Conjectures.Cuts.Taskb7a744f4a6da73e2ae276daf : (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 ≤ (1000 : ℕ) → Even x2 → ((3 / 10 : ℝ) + (1 / 10 : ℝ)) * ↑{x6 ∈ Finset.range x2 | Nat.Prime x6 ∧ x2 < (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x6 ∧ x2 < (x2 - x6).minFac ^ (5 : ℕ)}.card ≤ ↑{x6 ∈ {x6 ∈ Finset.range x2 | Nat.Prime x6 ∧ x2 < (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x6 ∧ x2 < (x2 - x6).minFac ^ (5 : ℕ)} | Odd (ArithmeticFunction.cardFactors (x2 - x6))}.card) := by
  refine ⟨1001, ?_⟩
  intro x2 h1 h2 h3
  omega

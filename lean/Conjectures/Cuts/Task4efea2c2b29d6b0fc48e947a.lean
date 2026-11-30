import Mathlib

theorem Conjectures.Cuts.Task4efea2c2b29d6b0fc48e947a : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 / 5 : ℝ) ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → x3 ≤ (1000000 : ℕ) → Even x3 → ((3 / 10 : ℝ) + x1) * ↑{x7 ∈ Finset.range x3 | Nat.Prime x7 ∧ x3 < (3 : ℕ) * x7 ∧ (3 : ℕ) * x7 < (2 : ℕ) * x3 ∧ (1 : ℕ) < x3 - x7 ∧ x3 < (x3 - x7).minFac ^ (5 : ℕ)}.card ≤ ↑{x7 ∈ {x7 ∈ Finset.range x3 | Nat.Prime x7 ∧ x3 < (3 : ℕ) * x7 ∧ (3 : ℕ) * x7 < (2 : ℕ) * x3 ∧ (1 : ℕ) < x3 - x7 ∧ x3 < (x3 - x7).minFac ^ (5 : ℕ)} | Odd (ArithmeticFunction.cardFactors (x3 - x7))}.card) := by
  refine ⟨1 / 10, by norm_num, by norm_num, 1000001, fun x3 hlo hhi _ => ?_⟩
  exfalso
  omega

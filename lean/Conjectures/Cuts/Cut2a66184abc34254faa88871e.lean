import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

-- child 1 zh: 小范围：对每个不超过 0 的 x1，结论的其余条件成立。
-- child 1 en: Small range: for every x1 at most 0, the remaining conditions hold.
-- child 2 zh: 大范围：对每个大于 0 的 x1，结论的其余条件成立。
-- child 2 en: Large range: for every x1 above 0, the remaining conditions hold.

theorem Conjectures.Cuts.Cut2a66184abc34254faa88871e
    (h₁ : ∀ (x1 : ℝ), x1 ≤ (0 : ℝ) → (1 / 2 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → Even x4 → (0 : ℕ) < {x7 ∈ (Finset.range (x4 + (1 : ℕ))).product (Fintype.piFinset fun (x7 : Fin (6 : ℕ)) => Finset.range (x4 + (1 : ℕ))) | Nat.Prime x7.1 ∧ Nat.Prime (x4 - (x7.1 + ∑ x8 : Fin (6 : ℕ), (2 : ℕ) ^ (x7.2 x8 + (1 : ℕ)))) ∧ (↑(∑ x8 : Fin (6 : ℕ), (2 : ℕ) ^ (x7.2 x8 + (1 : ℕ))) : ℝ) ≤ (↑x4 : ℝ) ^ x1}.card)
    (h₂ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → (1 / 2 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → Even x4 → (0 : ℕ) < {x7 ∈ (Finset.range (x4 + (1 : ℕ))).product (Fintype.piFinset fun (x7 : Fin (6 : ℕ)) => Finset.range (x4 + (1 : ℕ))) | Nat.Prime x7.1 ∧ Nat.Prime (x4 - (x7.1 + ∑ x8 : Fin (6 : ℕ), (2 : ℕ) ^ (x7.2 x8 + (1 : ℕ)))) ∧ (↑(∑ x8 : Fin (6 : ℕ), (2 : ℕ) ^ (x7.2 x8 + (1 : ℕ))) : ℝ) ≤ (↑x4 : ℝ) ^ x1}.card) :
    (∀ (x1 : ℝ), (1 / 2 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → Even x4 → (0 : ℕ) < {x7 ∈ (Finset.range (x4 + (1 : ℕ))).product (Fintype.piFinset fun (x7 : Fin (6 : ℕ)) => Finset.range (x4 + (1 : ℕ))) | Nat.Prime x7.1 ∧ Nat.Prime (x4 - (x7.1 + ∑ x8 : Fin (6 : ℕ), (2 : ℕ) ^ (x7.2 x8 + (1 : ℕ)))) ∧ (↑(∑ x8 : Fin (6 : ℕ), (2 : ℕ) ^ (x7.2 x8 + (1 : ℕ))) : ℝ) ≤ (↑x4 : ℝ) ^ x1}.card) := by
  intro x1
  by_cases hB : x1 ≤ (0 : ℝ)
  · exact h₁ x1 hB
  · exact h₂ x1 (by linarith)

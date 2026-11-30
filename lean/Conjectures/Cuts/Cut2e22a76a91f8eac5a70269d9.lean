import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

-- child 1 zh: 小范围：对每个不超过 1 的 x1，结论的其余条件成立。
-- child 1 en: Small range: for every x1 at most 1, the remaining conditions hold.
-- child 2 zh: 大范围：对每个大于 1 的 x1，结论的其余条件成立。
-- child 2 en: Large range: for every x1 above 1, the remaining conditions hold.

theorem Conjectures.Cuts.Cut2e22a76a91f8eac5a70269d9
    (h₁ : ∀ (x1 : ℕ), x1 ≤ (1 : ℕ) → (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), ↑{x8 ∈ {x8 ∈ Finset.Ico (x1 ^ x7) (x1 ^ (x7 + (1 : ℕ))) | ((x1.digits x8).all fun (x9 : ℕ) => Decidable.decide (x9 ∈ x3)) = Bool.true} | Even x8 ∧ ∀ x9 ∈ Finset.range (x8 + (1 : ℕ)), ¬(Nat.Prime x9 ∧ Nat.Prime (x8 - x9))}.card ≤ x6 * √↑x3.card ^ x7)
    (h₂ : ∀ (x1 : ℕ), (1 : ℕ) < x1 → (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), ↑{x8 ∈ {x8 ∈ Finset.Ico (x1 ^ x7) (x1 ^ (x7 + (1 : ℕ))) | ((x1.digits x8).all fun (x9 : ℕ) => Decidable.decide (x9 ∈ x3)) = Bool.true} | Even x8 ∧ ∀ x9 ∈ Finset.range (x8 + (1 : ℕ)), ¬(Nat.Prime x9 ∧ Nat.Prime (x8 - x9))}.card ≤ x6 * √↑x3.card ^ x7) :
    (∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), ↑{x8 ∈ {x8 ∈ Finset.Ico (x1 ^ x7) (x1 ^ (x7 + (1 : ℕ))) | ((x1.digits x8).all fun (x9 : ℕ) => Decidable.decide (x9 ∈ x3)) = Bool.true} | Even x8 ∧ ∀ x9 ∈ Finset.range (x8 + (1 : ℕ)), ¬(Nat.Prime x9 ∧ Nat.Prime (x8 - x9))}.card ≤ x6 * √↑x3.card ^ x7) := by
  intro x1
  by_cases hB : x1 ≤ (1 : ℕ)
  · exact h₁ x1 hB
  · exact h₂ x1 (by omega)

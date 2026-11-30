import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

-- child 1 zh: 小范围：存在阈值，使不超过 1000000 的每个 x2（不小于阈值）都满足结论的其余条件。
-- child 1 en: Small range: there is a threshold beyond which every x2 at most 1000000 satisfies
-- the remaining conditions of the conclusion.
-- child 2 zh: 大范围：存在阈值，使大于 1000000 的每个 x2（不小于阈值）都满足结论的其余条件。
-- child 2 en: Large range: there is a threshold beyond which every x2 above 1000000 satisfies
-- the remaining conditions of the conclusion.

theorem Conjectures.Cuts.Cuta2498c0e1bc340513802b356
    (h₁ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 ≤ (1000000 : ℕ) → Even x2 → (2 : ℝ) * ↑{x5 ∈ Finset.range x2 | Nat.Prime x5 ∧ x2 < (3 : ℕ) * x5 ∧ (3 : ℕ) * x5 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x5 ∧ x2 < (x2 - x5).minFac ^ (5 : ℕ)}.card ≤ (5 : ℝ) * ∑ x5 ∈ Finset.range x2 with Nat.Prime x5 ∧ x2 < (3 : ℕ) * x5 ∧ (3 : ℕ) * x5 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x5 ∧ x2 < (x2 - x5).minFac ^ (5 : ℕ), ↑(ArithmeticFunction.liouville (x2 - x5)) + (10 : ℝ) * ↑{x5 ∈ {x5 ∈ Finset.range x2 | Nat.Prime x5 ∧ x2 < (3 : ℕ) * x5 ∧ (3 : ℕ) * x5 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x5 ∧ x2 < (x2 - x5).minFac ^ (5 : ℕ)} | Nat.Prime (x2 - x5)}.card)
    (h₂ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (1000000 : ℕ) < x2 → Even x2 → (2 : ℝ) * ↑{x5 ∈ Finset.range x2 | Nat.Prime x5 ∧ x2 < (3 : ℕ) * x5 ∧ (3 : ℕ) * x5 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x5 ∧ x2 < (x2 - x5).minFac ^ (5 : ℕ)}.card ≤ (5 : ℝ) * ∑ x5 ∈ Finset.range x2 with Nat.Prime x5 ∧ x2 < (3 : ℕ) * x5 ∧ (3 : ℕ) * x5 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x5 ∧ x2 < (x2 - x5).minFac ^ (5 : ℕ), ↑(ArithmeticFunction.liouville (x2 - x5)) + (10 : ℝ) * ↑{x5 ∈ {x5 ∈ Finset.range x2 | Nat.Prime x5 ∧ x2 < (3 : ℕ) * x5 ∧ (3 : ℕ) * x5 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x5 ∧ x2 < (x2 - x5).minFac ^ (5 : ℕ)} | Nat.Prime (x2 - x5)}.card) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → (2 : ℝ) * ↑{x5 ∈ Finset.range x2 | Nat.Prime x5 ∧ x2 < (3 : ℕ) * x5 ∧ (3 : ℕ) * x5 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x5 ∧ x2 < (x2 - x5).minFac ^ (5 : ℕ)}.card ≤ (5 : ℝ) * ∑ x5 ∈ Finset.range x2 with Nat.Prime x5 ∧ x2 < (3 : ℕ) * x5 ∧ (3 : ℕ) * x5 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x5 ∧ x2 < (x2 - x5).minFac ^ (5 : ℕ), ↑(ArithmeticFunction.liouville (x2 - x5)) + (10 : ℝ) * ↑{x5 ∈ {x5 ∈ Finset.range x2 | Nat.Prime x5 ∧ x2 < (3 : ℕ) * x5 ∧ (3 : ℕ) * x5 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x5 ∧ x2 < (x2 - x5).minFac ^ (5 : ℕ)} | Nat.Prime (x2 - x5)}.card) := by
  obtain ⟨N1, h1⟩ := h₁
  obtain ⟨N2, h2⟩ := h₂
  refine ⟨max N1 N2, ?_⟩
  intro x2 hx
  by_cases hB : x2 ≤ (1000000 : ℕ)
  · exact h1 x2 (le_trans (le_max_left N1 N2) hx) hB
  · exact h2 x2 (le_trans (le_max_right N1 N2) hx) (by omega)

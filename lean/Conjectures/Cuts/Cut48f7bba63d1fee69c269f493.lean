import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

-- child 1 zh: 小范围：对每个不超过 0 的 x1，结论的其余条件成立。
-- child 1 en: Small range: for every x1 at most 0, the remaining conditions hold.
-- child 2 zh: 大范围：对每个大于 0 的 x1，结论的其余条件成立。
-- child 2 en: Large range: for every x1 above 0, the remaining conditions hold.

theorem Conjectures.Cuts.Cut48f7bba63d1fee69c269f493
    (h₁ : ∀ (x1 : ℝ), x1 ≤ (0 : ℝ) → (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → ↑{x6 ∈ Finset.Ioc (x4 + x4 / (2 : ℕ)) ((2 : ℕ) * x4) | (4 : ℕ) ≤ x6 ∧ Even x6 ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), Nat.Prime x7 ∧ Nat.Prime (x6 - x7)}.card ≤ x1 * √↑x4)
    (h₂ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → ↑{x6 ∈ Finset.Ioc (x4 + x4 / (2 : ℕ)) ((2 : ℕ) * x4) | (4 : ℕ) ≤ x6 ∧ Even x6 ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), Nat.Prime x7 ∧ Nat.Prime (x6 - x7)}.card ≤ x1 * √↑x4) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → ↑{x6 ∈ Finset.Ioc (x4 + x4 / (2 : ℕ)) ((2 : ℕ) * x4) | (4 : ℕ) ≤ x6 ∧ Even x6 ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), Nat.Prime x7 ∧ Nat.Prime (x6 - x7)}.card ≤ x1 * √↑x4) := by
  intro x1
  by_cases hB : x1 ≤ (0 : ℝ)
  · exact h₁ x1 hB
  · exact h₂ x1 (by linarith)

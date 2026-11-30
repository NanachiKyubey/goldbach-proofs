import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

-- child 1 zh: 小范围：对每个不超过 1 的 x1，结论的其余条件成立。
-- child 1 en: Small range: for every x1 at most 1, the remaining conditions hold.
-- child 2 zh: 大范围：对每个大于 1 的 x1，结论的其余条件成立。
-- child 2 en: Large range: for every x1 above 1, the remaining conditions hold.

theorem Conjectures.Cuts.Cut5d8891d734192b5e0eec9baf
    (h₁ : ∀ (x1 : ℝ), x1 ≤ (1 : ℝ) → (0 : ℝ) < x1 → ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∃ (x5 : ℕ), ∀ x6 ≥ x5, ↑{x8 : ℕ | x8 ∈ Finset.Ioc x6 ((2 : ℕ) * x6) ∧ Even x8 ∧ ∑ x9 ∈ Finset.range (x8 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x9 * ArithmeticFunction.vonMangoldt (x8 - x9) ≤ x1 * √↑x8 * Real.log ↑x8}.ncard ≤ x3 * √↑x6)
    (h₂ : ∀ (x1 : ℝ), (1 : ℝ) < x1 → (0 : ℝ) < x1 → ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∃ (x5 : ℕ), ∀ x6 ≥ x5, ↑{x8 : ℕ | x8 ∈ Finset.Ioc x6 ((2 : ℕ) * x6) ∧ Even x8 ∧ ∑ x9 ∈ Finset.range (x8 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x9 * ArithmeticFunction.vonMangoldt (x8 - x9) ≤ x1 * √↑x8 * Real.log ↑x8}.ncard ≤ x3 * √↑x6) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∃ (x5 : ℕ), ∀ x6 ≥ x5, ↑{x8 : ℕ | x8 ∈ Finset.Ioc x6 ((2 : ℕ) * x6) ∧ Even x8 ∧ ∑ x9 ∈ Finset.range (x8 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x9 * ArithmeticFunction.vonMangoldt (x8 - x9) ≤ x1 * √↑x8 * Real.log ↑x8}.ncard ≤ x3 * √↑x6) := by
  intro x1
  by_cases hB : x1 ≤ (1 : ℝ)
  · exact h₁ x1 hB
  · exact h₂ x1 (by linarith)

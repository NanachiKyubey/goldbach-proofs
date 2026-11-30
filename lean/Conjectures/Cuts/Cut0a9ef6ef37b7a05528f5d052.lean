import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

-- child 1 zh: 小范围：前置条件不变，对每个不超过 10000000000 的 x3，结论的其余条件成立。
-- child 1 en: Small range: with the same leading hypotheses, for every x3 at most 10000000000, the remaining conditions hold.
-- child 2 zh: 大范围：前置条件不变，对每个大于 10000000000 的 x3，结论的其余条件成立。
-- child 2 en: Large range: with the same leading hypotheses, for every x3 above 10000000000, the remaining conditions hold.

theorem Conjectures.Cuts.Cut0a9ef6ef37b7a05528f5d052
    (h₁ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 →x3 ≤ (10000000000 : ℕ) →  |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3))
    (h₂ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 →(10000000000 : ℕ) < x3 →  |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) := by
  intro x1 x2 x3 h1 h2 h3 h4 h5 h6
  by_cases hB : x3 ≤ (10000000000 : ℕ)
  · exact h₁ x1 x2 x3 h1 h2 h3 h4 h5 h6 hB
  · exact h₂ x1 x2 x3 h1 h2 h3 h4 h5 h6 (Nat.lt_of_not_le hB)

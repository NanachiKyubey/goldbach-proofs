import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

-- child 1 zh: 小范围：对每个不超过 0 的 x1，结论的其余条件成立。
-- child 1 en: Small range: for every x1 at most 0, the remaining conditions hold.
-- child 2 zh: 大范围：对每个大于 0 的 x1，结论的其余条件成立。
-- child 2 en: Large range: for every x1 above 0, the remaining conditions hold.

theorem Conjectures.Cuts.Cutfe47585c33bdff4c10d85d7f
    (h₁ : ∀ (x1 : ℝ), x1 ≤ (0 : ℝ) → (10 : ℝ) ^ (6 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) → ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log x1) + 0.261497 + (2 : ℝ) / (√x1 * Real.log x1))
    (h₂ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → (10 : ℝ) ^ (6 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) → ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log x1) + 0.261497 + (2 : ℝ) / (√x1 * Real.log x1)) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) → ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log x1) + 0.261497 + (2 : ℝ) / (√x1 * Real.log x1)) := by
  intro x1
  by_cases hB : x1 ≤ (0 : ℝ)
  · exact h₁ x1 hB
  · exact h₂ x1 (by linarith)

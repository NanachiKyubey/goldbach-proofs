import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.Floor.Defs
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

theorem Conjectures.Cuts.Cut7feb1957261055bd8248f2a4
    (h₁ : ∀ (x1 : ℝ), x1 ≤ (0 : ℝ) → Real.exp (100 : ℝ) < x1 → Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x3 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x3 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x3 : ℕ) : ℝ))) - 2964e-9 / Real.log x1 ≤ ∑ x3 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x3, (1 : ℝ) / (↑x3 : ℝ) ∧ ∑ x3 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x3, (1 : ℝ) / (↑x3 : ℝ) ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x3 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x3 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x3 : ℕ) : ℝ))) + 6836e-9 / Real.log x1)
    (h₂ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → Real.exp (100 : ℝ) < x1 → Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x3 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x3 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x3 : ℕ) : ℝ))) - 2964e-9 / Real.log x1 ≤ ∑ x3 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x3, (1 : ℝ) / (↑x3 : ℝ) ∧ ∑ x3 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x3, (1 : ℝ) / (↑x3 : ℝ) ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x3 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x3 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x3 : ℕ) : ℝ))) + 6836e-9 / Real.log x1) :
    (∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 → Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x3 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x3 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x3 : ℕ) : ℝ))) - 2964e-9 / Real.log x1 ≤ ∑ x3 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x3, (1 : ℝ) / (↑x3 : ℝ) ∧ ∑ x3 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x3, (1 : ℝ) / (↑x3 : ℝ) ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x3 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x3 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x3 : ℕ) : ℝ))) + 6836e-9 / Real.log x1) := by
  intro x1
  by_cases hB : x1 ≤ (0 : ℝ)
  · exact h₁ x1 hB
  · exact h₂ x1 (by linarith)

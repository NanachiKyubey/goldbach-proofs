import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

-- child 1 zh: 小范围：对每个不超过 1 的 x1，结论的其余条件成立。
-- child 1 en: Small range: for every x1 at most 1, the remaining conditions hold.
-- child 2 zh: 大范围：对每个大于 1 的 x1，结论的其余条件成立。
-- child 2 en: Large range: for every x1 above 1, the remaining conditions hold.

theorem Conjectures.Cuts.Cut360f81505f5ee3eebb112496
    (h₁ : ∀ (x1 : ℝ), x1 ≤ (1 : ℝ) → (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → (2 : ℕ) ≤ x4 → ∀ (x8 : ℤ) (x9 : ℝ), (0 : ℕ) < x5 → x5 ^ (2 : ℕ) ≤ x4 → x8.natAbs.Coprime x5 → |x9 - ↑x8 / ↑x5| ≤ (1 : ℝ) / (↑x5 * √↑x4) → ↑x4 ^ (5 / 12 : ℝ) ≤ Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|) → ‖∑ x15 ∈ Finset.range x4, ↑(ArithmeticFunction.vonMangoldt x15) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x15 * x9) * Complex.I)‖ ≤ ↑x4 ^ x1 * ↑x4 / √(Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|)))
    (h₂ : ∀ (x1 : ℝ), (1 : ℝ) < x1 → (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → (2 : ℕ) ≤ x4 → ∀ (x8 : ℤ) (x9 : ℝ), (0 : ℕ) < x5 → x5 ^ (2 : ℕ) ≤ x4 → x8.natAbs.Coprime x5 → |x9 - ↑x8 / ↑x5| ≤ (1 : ℝ) / (↑x5 * √↑x4) → ↑x4 ^ (5 / 12 : ℝ) ≤ Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|) → ‖∑ x15 ∈ Finset.range x4, ↑(ArithmeticFunction.vonMangoldt x15) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x15 * x9) * Complex.I)‖ ≤ ↑x4 ^ x1 * ↑x4 / √(Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|))) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → (2 : ℕ) ≤ x4 → ∀ (x8 : ℤ) (x9 : ℝ), (0 : ℕ) < x5 → x5 ^ (2 : ℕ) ≤ x4 → x8.natAbs.Coprime x5 → |x9 - ↑x8 / ↑x5| ≤ (1 : ℝ) / (↑x5 * √↑x4) → ↑x4 ^ (5 / 12 : ℝ) ≤ Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|) → ‖∑ x15 ∈ Finset.range x4, ↑(ArithmeticFunction.vonMangoldt x15) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x15 * x9) * Complex.I)‖ ≤ ↑x4 ^ x1 * ↑x4 / √(Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|))) := by
  intro x1
  by_cases hB : x1 ≤ (1 : ℝ)
  · exact h₁ x1 hB
  · exact h₂ x1 (by linarith)

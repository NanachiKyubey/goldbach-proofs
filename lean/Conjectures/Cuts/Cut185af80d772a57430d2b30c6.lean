import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Complex.Basic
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

theorem Conjectures.Cuts.Cut185af80d772a57430d2b30c6
    (h₁ : ∀ (x1 : ℝ), x1 ≤ (1 : ℝ) → (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℕ), (0 : ℝ) < x3 ∧ ∀ x5 ≥ x4, ∃ (x7 : ℕ → ℝ), (∀ (x8 : ℕ) [x9 : NeZero x8], x8 ∈ Finset.Icc (1 : ℕ) ⌊(↑x5 : ℝ) ^ (3 / 5 : ℝ)⌋₊ → ∀ (x11 : ℕ), x11.Coprime x8 → ∀ (x13 : Finset (DirichletCharacter ℂ x8)), (∀ (x14 : DirichletCharacter ℂ x8), x14 ∈ x13 ↔ x14 ≠ (1 : DirichletCharacter ℂ x8) ∧ ¬x14.IsPrimitive) → ‖∑ x15 ∈ x13, (x15 : ZMod x8 → ℂ) (↑x11 : ZMod x8)⁻¹ * ∑ x16 ∈ Finset.Icc (1 : ℕ) x5, (x15 : ZMod x8 → ℂ) (↑x16 : ZMod x8) * (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x16) : ℂ)‖ ≤ x7 x8 * (↑x8.totient : ℝ)) ∧ ∑ x8 ∈ Finset.Icc (1 : ℕ) ⌊(↑x5 : ℝ) ^ (3 / 5 : ℝ)⌋₊, x7 x8 ≤ x3 * (↑x5 : ℝ) / Real.log (↑x5 : ℝ) ^ x1)
    (h₂ : ∀ (x1 : ℝ), (1 : ℝ) < x1 → (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℕ), (0 : ℝ) < x3 ∧ ∀ x5 ≥ x4, ∃ (x7 : ℕ → ℝ), (∀ (x8 : ℕ) [x9 : NeZero x8], x8 ∈ Finset.Icc (1 : ℕ) ⌊(↑x5 : ℝ) ^ (3 / 5 : ℝ)⌋₊ → ∀ (x11 : ℕ), x11.Coprime x8 → ∀ (x13 : Finset (DirichletCharacter ℂ x8)), (∀ (x14 : DirichletCharacter ℂ x8), x14 ∈ x13 ↔ x14 ≠ (1 : DirichletCharacter ℂ x8) ∧ ¬x14.IsPrimitive) → ‖∑ x15 ∈ x13, (x15 : ZMod x8 → ℂ) (↑x11 : ZMod x8)⁻¹ * ∑ x16 ∈ Finset.Icc (1 : ℕ) x5, (x15 : ZMod x8 → ℂ) (↑x16 : ZMod x8) * (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x16) : ℂ)‖ ≤ x7 x8 * (↑x8.totient : ℝ)) ∧ ∑ x8 ∈ Finset.Icc (1 : ℕ) ⌊(↑x5 : ℝ) ^ (3 / 5 : ℝ)⌋₊, x7 x8 ≤ x3 * (↑x5 : ℝ) / Real.log (↑x5 : ℝ) ^ x1) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℕ), (0 : ℝ) < x3 ∧ ∀ x5 ≥ x4, ∃ (x7 : ℕ → ℝ), (∀ (x8 : ℕ) [x9 : NeZero x8], x8 ∈ Finset.Icc (1 : ℕ) ⌊(↑x5 : ℝ) ^ (3 / 5 : ℝ)⌋₊ → ∀ (x11 : ℕ), x11.Coprime x8 → ∀ (x13 : Finset (DirichletCharacter ℂ x8)), (∀ (x14 : DirichletCharacter ℂ x8), x14 ∈ x13 ↔ x14 ≠ (1 : DirichletCharacter ℂ x8) ∧ ¬x14.IsPrimitive) → ‖∑ x15 ∈ x13, (x15 : ZMod x8 → ℂ) (↑x11 : ZMod x8)⁻¹ * ∑ x16 ∈ Finset.Icc (1 : ℕ) x5, (x15 : ZMod x8 → ℂ) (↑x16 : ZMod x8) * (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x16) : ℂ)‖ ≤ x7 x8 * (↑x8.totient : ℝ)) ∧ ∑ x8 ∈ Finset.Icc (1 : ℕ) ⌊(↑x5 : ℝ) ^ (3 / 5 : ℝ)⌋₊, x7 x8 ≤ x3 * (↑x5 : ℝ) / Real.log (↑x5 : ℝ) ^ x1) := by
  intro x1
  by_cases hB : x1 ≤ (1 : ℝ)
  · exact h₁ x1 hB
  · exact h₂ x1 (by linarith)

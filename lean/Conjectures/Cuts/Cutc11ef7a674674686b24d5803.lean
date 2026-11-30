import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

-- child 1 zh: 小范围：对每个不超过 0 的 x1，结论的其余条件成立。
-- child 1 en: Small range: for every x1 at most 0, the remaining conditions hold.
-- child 2 zh: 大范围：对每个大于 0 的 x1，结论的其余条件成立。
-- child 2 en: Large range: for every x1 above 0, the remaining conditions hold.

theorem Conjectures.Cuts.Cutc11ef7a674674686b24d5803
    (h₁ : ∀ (x1 : ℝ), x1 ≤ (0 : ℝ) → (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → Even x4 → (∑ x7 ∈ Finset.range (x4 + (1 : ℕ)) with (3 : ℕ) * x7 ≤ (2 : ℕ) * x4 ∧ (2 : ℕ) * x4 ≤ (6 : ℕ) * x7, ∑ x8 ∈ Finset.range (3 : ℕ), (if Nat.Prime x7 then Real.log ↑x7 else (0 : ℝ)) * if (x4 + (2 : ℕ) * x8 - (2 : ℕ) - x7).Coprime (30 : ℕ) then (15 / 4 : ℝ) else (0 : ℝ)) ≤ ((2 : ℝ) * ∑ x7 ∈ Finset.range (x4 + (1 : ℕ)) with (3 : ℕ) * x7 ≤ (2 : ℕ) * x4 ∧ (2 : ℕ) * x4 ≤ (6 : ℕ) * x7, ∑ x8 ∈ Finset.range (3 : ℕ), (if Nat.Prime x7 then Real.log ↑x7 else (0 : ℝ)) * if Nat.Prime (x4 + (2 : ℕ) * x8 - (2 : ℕ) - x7) then Real.log ↑(x4 + (2 : ℕ) * x8 - (2 : ℕ) - x7) else (0 : ℝ)) + x1 * ↑x4)
    (h₂ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → Even x4 → (∑ x7 ∈ Finset.range (x4 + (1 : ℕ)) with (3 : ℕ) * x7 ≤ (2 : ℕ) * x4 ∧ (2 : ℕ) * x4 ≤ (6 : ℕ) * x7, ∑ x8 ∈ Finset.range (3 : ℕ), (if Nat.Prime x7 then Real.log ↑x7 else (0 : ℝ)) * if (x4 + (2 : ℕ) * x8 - (2 : ℕ) - x7).Coprime (30 : ℕ) then (15 / 4 : ℝ) else (0 : ℝ)) ≤ ((2 : ℝ) * ∑ x7 ∈ Finset.range (x4 + (1 : ℕ)) with (3 : ℕ) * x7 ≤ (2 : ℕ) * x4 ∧ (2 : ℕ) * x4 ≤ (6 : ℕ) * x7, ∑ x8 ∈ Finset.range (3 : ℕ), (if Nat.Prime x7 then Real.log ↑x7 else (0 : ℝ)) * if Nat.Prime (x4 + (2 : ℕ) * x8 - (2 : ℕ) - x7) then Real.log ↑(x4 + (2 : ℕ) * x8 - (2 : ℕ) - x7) else (0 : ℝ)) + x1 * ↑x4) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → Even x4 → (∑ x7 ∈ Finset.range (x4 + (1 : ℕ)) with (3 : ℕ) * x7 ≤ (2 : ℕ) * x4 ∧ (2 : ℕ) * x4 ≤ (6 : ℕ) * x7, ∑ x8 ∈ Finset.range (3 : ℕ), (if Nat.Prime x7 then Real.log ↑x7 else (0 : ℝ)) * if (x4 + (2 : ℕ) * x8 - (2 : ℕ) - x7).Coprime (30 : ℕ) then (15 / 4 : ℝ) else (0 : ℝ)) ≤ ((2 : ℝ) * ∑ x7 ∈ Finset.range (x4 + (1 : ℕ)) with (3 : ℕ) * x7 ≤ (2 : ℕ) * x4 ∧ (2 : ℕ) * x4 ≤ (6 : ℕ) * x7, ∑ x8 ∈ Finset.range (3 : ℕ), (if Nat.Prime x7 then Real.log ↑x7 else (0 : ℝ)) * if Nat.Prime (x4 + (2 : ℕ) * x8 - (2 : ℕ) - x7) then Real.log ↑(x4 + (2 : ℕ) * x8 - (2 : ℕ) - x7) else (0 : ℝ)) + x1 * ↑x4) := by
  intro x1
  by_cases hB : x1 ≤ (0 : ℝ)
  · exact h₁ x1 hB
  · exact h₂ x1 (by linarith)

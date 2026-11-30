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

theorem Conjectures.Cuts.Cut3a0d37df93d4ad03c9c50815
    (h₁ : ∀ (x1 : ℝ), x1 ≤ (0 : ℝ) → (1 / 2 : ℝ) < x1 → x1 ≤ (1 : ℝ) → ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → Even x5 → (∑ x8 ∈ Finset.range (x5 + (1 : ℕ)) with (3 : ℕ) * x8 ≤ (2 : ℕ) * x5 ∧ (2 : ℕ) * x5 ≤ (6 : ℕ) * x8, ∑ x9 ∈ Finset.range (3 : ℕ), (if Nat.Prime x8 then Real.log ↑x8 else (0 : ℝ)) * if (x5 + (2 : ℕ) * x9 - (2 : ℕ) - x8).Coprime (30 : ℕ) then (15 / 4 : ℝ) else (0 : ℝ)) ≤ ((2 : ℝ) * ∑ x8 ∈ Finset.range (x5 + (1 : ℕ)) with (3 : ℕ) * x8 ≤ (2 : ℕ) * x5 ∧ (2 : ℕ) * x5 ≤ (6 : ℕ) * x8, ∑ x9 ∈ Finset.range (3 : ℕ), (if Nat.Prime x8 then Real.log ↑x8 else (0 : ℝ)) * if Nat.Prime (x5 + (2 : ℕ) * x9 - (2 : ℕ) - x8) then Real.log ↑(x5 + (2 : ℕ) * x9 - (2 : ℕ) - x8) else (0 : ℝ)) + x1 * ↑x5)
    (h₂ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → (1 / 2 : ℝ) < x1 → x1 ≤ (1 : ℝ) → ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → Even x5 → (∑ x8 ∈ Finset.range (x5 + (1 : ℕ)) with (3 : ℕ) * x8 ≤ (2 : ℕ) * x5 ∧ (2 : ℕ) * x5 ≤ (6 : ℕ) * x8, ∑ x9 ∈ Finset.range (3 : ℕ), (if Nat.Prime x8 then Real.log ↑x8 else (0 : ℝ)) * if (x5 + (2 : ℕ) * x9 - (2 : ℕ) - x8).Coprime (30 : ℕ) then (15 / 4 : ℝ) else (0 : ℝ)) ≤ ((2 : ℝ) * ∑ x8 ∈ Finset.range (x5 + (1 : ℕ)) with (3 : ℕ) * x8 ≤ (2 : ℕ) * x5 ∧ (2 : ℕ) * x5 ≤ (6 : ℕ) * x8, ∑ x9 ∈ Finset.range (3 : ℕ), (if Nat.Prime x8 then Real.log ↑x8 else (0 : ℝ)) * if Nat.Prime (x5 + (2 : ℕ) * x9 - (2 : ℕ) - x8) then Real.log ↑(x5 + (2 : ℕ) * x9 - (2 : ℕ) - x8) else (0 : ℝ)) + x1 * ↑x5) :
    (∀ (x1 : ℝ), (1 / 2 : ℝ) < x1 → x1 ≤ (1 : ℝ) → ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → Even x5 → (∑ x8 ∈ Finset.range (x5 + (1 : ℕ)) with (3 : ℕ) * x8 ≤ (2 : ℕ) * x5 ∧ (2 : ℕ) * x5 ≤ (6 : ℕ) * x8, ∑ x9 ∈ Finset.range (3 : ℕ), (if Nat.Prime x8 then Real.log ↑x8 else (0 : ℝ)) * if (x5 + (2 : ℕ) * x9 - (2 : ℕ) - x8).Coprime (30 : ℕ) then (15 / 4 : ℝ) else (0 : ℝ)) ≤ ((2 : ℝ) * ∑ x8 ∈ Finset.range (x5 + (1 : ℕ)) with (3 : ℕ) * x8 ≤ (2 : ℕ) * x5 ∧ (2 : ℕ) * x5 ≤ (6 : ℕ) * x8, ∑ x9 ∈ Finset.range (3 : ℕ), (if Nat.Prime x8 then Real.log ↑x8 else (0 : ℝ)) * if Nat.Prime (x5 + (2 : ℕ) * x9 - (2 : ℕ) - x8) then Real.log ↑(x5 + (2 : ℕ) * x9 - (2 : ℕ) - x8) else (0 : ℝ)) + x1 * ↑x5) := by
  intro x1
  by_cases hB : x1 ≤ (0 : ℝ)
  · exact h₁ x1 hB
  · exact h₂ x1 (by linarith)

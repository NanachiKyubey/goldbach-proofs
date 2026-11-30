import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

-- child 1 zh: 小范围：对每个不超过 1 的 x1，结论的其余条件成立。
-- child 1 en: Small range: for every x1 at most 1, the remaining conditions hold.
-- child 2 zh: 大范围：对每个大于 1 的 x1，结论的其余条件成立。
-- child 2 en: Large range: for every x1 above 1, the remaining conditions hold.

theorem Conjectures.Cuts.Cut7c15f173fd2b165866a2c18f
    (h₁ : ∀ (x1 : ℝ), x1 ≤ (1 : ℝ) → (0 : ℝ) < x1 → x1 ≤ (1 : ℝ) → ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → Even x5 → ∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ Nat.Prime x9 ∧ ∃ (x10 : Fin (6 : ℕ) → ℕ), x5 = x8 + x9 + ∑ x11 : Fin (6 : ℕ), (2 : ℕ) ^ (x10 x11 + (1 : ℕ)) ∧ (↑(∑ x11 : Fin (6 : ℕ), (2 : ℕ) ^ (x10 x11 + (1 : ℕ))) : ℝ) ≤ (↑x5 : ℝ) ^ x1 ∧ x9 ≤ x8)
    (h₂ : ∀ (x1 : ℝ), (1 : ℝ) < x1 → (0 : ℝ) < x1 → x1 ≤ (1 : ℝ) → ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → Even x5 → ∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ Nat.Prime x9 ∧ ∃ (x10 : Fin (6 : ℕ) → ℕ), x5 = x8 + x9 + ∑ x11 : Fin (6 : ℕ), (2 : ℕ) ^ (x10 x11 + (1 : ℕ)) ∧ (↑(∑ x11 : Fin (6 : ℕ), (2 : ℕ) ^ (x10 x11 + (1 : ℕ))) : ℝ) ≤ (↑x5 : ℝ) ^ x1 ∧ x9 ≤ x8) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → x1 ≤ (1 : ℝ) → ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → Even x5 → ∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ Nat.Prime x9 ∧ ∃ (x10 : Fin (6 : ℕ) → ℕ), x5 = x8 + x9 + ∑ x11 : Fin (6 : ℕ), (2 : ℕ) ^ (x10 x11 + (1 : ℕ)) ∧ (↑(∑ x11 : Fin (6 : ℕ), (2 : ℕ) ^ (x10 x11 + (1 : ℕ))) : ℝ) ≤ (↑x5 : ℝ) ^ x1 ∧ x9 ≤ x8) := by
  intro x1
  by_cases hB : x1 ≤ (1 : ℝ)
  · exact h₁ x1 hB
  · exact h₂ x1 (by linarith)

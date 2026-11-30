import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

-- child 1 zh: 小范围：原有条件下再加 x1 ≤ (1 / 2 : ℝ)。
-- child 1 en: Small range: the same hypotheses plus x1 ≤ (1 / 2 : ℝ).
-- child 2 zh: 大范围：原有条件下再加 (1 / 2 : ℝ) ≤ x1。
-- child 2 en: Large range: the same hypotheses plus (1 / 2 : ℝ) ≤ x1.

theorem Conjectures.Cuts.Cut7b894ebce7b443e02b56905b
    (h₁ : ∀ (x1 : ℝ),  (0 : ℝ) < x1 → x1 ≤ (1 : ℝ) → x1 ≤ (1 / 2 : ℝ) → ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → Even x5 → ∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ Nat.Prime x9 ∧ ∃ (x10 : Fin (6 : ℕ) → ℕ), x5 = x8 + x9 + ∑ x11 : Fin (6 : ℕ), (2 : ℕ) ^ (x10 x11 + (1 : ℕ)) ∧ (↑(∑ x11 : Fin (6 : ℕ), (2 : ℕ) ^ (x10 x11 + (1 : ℕ))) : ℝ) ≤ (↑x5 : ℝ) ^ x1 ∧ x8 ≤ x9)
    (h₂ : ∀ (x1 : ℝ),  (0 : ℝ) < x1 → x1 ≤ (1 : ℝ) → (1 / 2 : ℝ) ≤ x1 → ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → Even x5 → ∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ Nat.Prime x9 ∧ ∃ (x10 : Fin (6 : ℕ) → ℕ), x5 = x8 + x9 + ∑ x11 : Fin (6 : ℕ), (2 : ℕ) ^ (x10 x11 + (1 : ℕ)) ∧ (↑(∑ x11 : Fin (6 : ℕ), (2 : ℕ) ^ (x10 x11 + (1 : ℕ))) : ℝ) ≤ (↑x5 : ℝ) ^ x1 ∧ x8 ≤ x9) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → x1 ≤ (1 : ℝ) → ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → Even x5 → ∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ Nat.Prime x9 ∧ ∃ (x10 : Fin (6 : ℕ) → ℕ), x5 = x8 + x9 + ∑ x11 : Fin (6 : ℕ), (2 : ℕ) ^ (x10 x11 + (1 : ℕ)) ∧ (↑(∑ x11 : Fin (6 : ℕ), (2 : ℕ) ^ (x10 x11 + (1 : ℕ))) : ℝ) ≤ (↑x5 : ℝ) ^ x1 ∧ x8 ≤ x9) := by
  intro x1 h1 h2
  by_cases hcut : x1 ≤ (1 / 2 : ℝ)
  · exact h₁ x1 h1 h2 hcut
  · exact h₂ x1 h1 h2 (le_of_lt (lt_of_not_ge hcut))

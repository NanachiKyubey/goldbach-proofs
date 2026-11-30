import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

-- child 1 zh: 小范围：原有条件下再加 x1 ≤ (1 : ℝ)。
-- child 1 en: Small range: the same hypotheses plus x1 ≤ (1 : ℝ).
-- child 2 zh: 大范围：原有条件下再加 (1 : ℝ) ≤ x1。
-- child 2 en: Large range: the same hypotheses plus (1 : ℝ) ≤ x1.

theorem Conjectures.Cuts.Cut764f411b109ee66ff1fcd588
    (h₁ : ∀ (x1 : ℝ),  (0 : ℝ) < x1 → x1 ≤ (1 : ℝ) → ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → (0 : ℕ) < x5 → x5 ≤ x4.sqrt → (↑{x9 ∈ Finset.range (x4 + (1 : ℕ)) | Nat.Prime x9 ∧ x9 + x5 ≤ x4 ∧ Nat.Prime (x9 + x5)}.card : ℝ) ≤ ((((283 / 50 : ℝ) + x1) * ∏' (x9 : ℕ), if Nat.Prime x9 ∧ (2 : ℕ) < x9 then (1 : ℝ) - (1 : ℝ) / ((↑x9 : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ)) * (↑x4 : ℝ) * ∏ x9 ∈ x5.primeFactors with (2 : ℕ) < x9, ((↑x9 : ℝ) - (1 : ℝ)) / ((↑x9 : ℝ) - (2 : ℝ))) / Real.log (↑x4 : ℝ) ^ (2 : ℕ))
    (h₂ : ∀ (x1 : ℝ),  (0 : ℝ) < x1 → (1 : ℝ) ≤ x1 → ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → (0 : ℕ) < x5 → x5 ≤ x4.sqrt → (↑{x9 ∈ Finset.range (x4 + (1 : ℕ)) | Nat.Prime x9 ∧ x9 + x5 ≤ x4 ∧ Nat.Prime (x9 + x5)}.card : ℝ) ≤ ((((283 / 50 : ℝ) + x1) * ∏' (x9 : ℕ), if Nat.Prime x9 ∧ (2 : ℕ) < x9 then (1 : ℝ) - (1 : ℝ) / ((↑x9 : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ)) * (↑x4 : ℝ) * ∏ x9 ∈ x5.primeFactors with (2 : ℕ) < x9, ((↑x9 : ℝ) - (1 : ℝ)) / ((↑x9 : ℝ) - (2 : ℝ))) / Real.log (↑x4 : ℝ) ^ (2 : ℕ)) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → (0 : ℕ) < x5 → x5 ≤ x4.sqrt → (↑{x9 ∈ Finset.range (x4 + (1 : ℕ)) | Nat.Prime x9 ∧ x9 + x5 ≤ x4 ∧ Nat.Prime (x9 + x5)}.card : ℝ) ≤ ((((283 / 50 : ℝ) + x1) * ∏' (x9 : ℕ), if Nat.Prime x9 ∧ (2 : ℕ) < x9 then (1 : ℝ) - (1 : ℝ) / ((↑x9 : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ)) * (↑x4 : ℝ) * ∏ x9 ∈ x5.primeFactors with (2 : ℕ) < x9, ((↑x9 : ℝ) - (1 : ℝ)) / ((↑x9 : ℝ) - (2 : ℝ))) / Real.log (↑x4 : ℝ) ^ (2 : ℕ)) := by
  intro x1 h1
  by_cases hcut : x1 ≤ (1 : ℝ)
  · exact h₁ x1 h1 hcut
  · exact h₂ x1 h1 (le_of_lt (lt_of_not_ge hcut))

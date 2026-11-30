import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card

-- child 1 zh: 固定常数：存在阈值，使每一对指数 (x5, x7) 下，x3 的一半除以对数平方不超过平移素数对的个数。
-- child 1 en: Fixed constant: there is a threshold beyond which, for every exponent pair (x5, x7),
-- half of x3 over squared log is at most the number of shifted prime pairs.
-- child 2 zh: 常数为正：1/2 为正，因此它可以作为结论要求的常数。
-- child 2 en: The constant is positive: 1/2 is positive, so it can serve as the constant demanded
-- by the conclusion.

theorem Conjectures.Cuts.Cut348cd4db03d1d006a3b9c31f
    (h₁ : ∃ (x2 : ℕ), ∀ x3 ≥ x2, ∀ x5 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x3 / (2 : ℕ) / (2 : ℕ)), ∀ x7 ∈ Finset.Icc (Nat.log (2 : ℕ) x3 / (2 : ℕ) / (2 : ℕ) + (1 : ℕ)) (Nat.log (2 : ℕ) x3 / (2 : ℕ)), (1 / 2 : ℝ) * ↑x3 / Real.log ↑x3 ^ (2 : ℕ) ≤ ↑{x9 ∈ Finset.Ico x3 ((2 : ℕ) * x3) | Nat.Prime (x9 - (2 : ℕ) ^ x5) ∧ Nat.Prime (x9 - (2 : ℕ) ^ x7)}.card)
    (h₂ : (0 : ℝ) < (1 / 2 : ℝ)) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ x3 ≥ x2, ∀ x5 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x3 / (2 : ℕ) / (2 : ℕ)), ∀ x7 ∈ Finset.Icc (Nat.log (2 : ℕ) x3 / (2 : ℕ) / (2 : ℕ) + (1 : ℕ)) (Nat.log (2 : ℕ) x3 / (2 : ℕ)), x1 * ↑x3 / Real.log ↑x3 ^ (2 : ℕ) ≤ ↑{x9 ∈ Finset.Ico x3 ((2 : ℕ) * x3) | Nat.Prime (x9 - (2 : ℕ) ^ x5) ∧ Nat.Prime (x9 - (2 : ℕ) ^ x7)}.card) := by
  exact ⟨(1 / 2 : ℝ), h₂, h₁⟩

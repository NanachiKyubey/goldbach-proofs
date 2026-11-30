import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- child 1 zh: 固定常数：存在阈值，使 3/10 加 1/10 倍的合格素数个数不超过其中因子个数为奇数的个数。
-- child 1 en: Fixed constant: there is a threshold beyond which 3/10 plus 1/10 times the number of
-- admissible primes is at most the number of those with an odd number of prime factors.
-- child 2 zh: 常数落在区间内：1/10 为正且小于 1/5，因此它可以作为结论要求的常数。
-- child 2 en: The constant lies in range: 1/10 is positive and below 1/5, so it can serve as the
-- constant demanded by the conclusion.

theorem Conjectures.Cuts.Cut6b319a3b4e9fb8259a184f03
    (h₁ : ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → Even x3 → ((3 / 10 : ℝ) + (1 / 10 : ℝ)) * ↑{x6 ∈ Finset.range x3 | Nat.Prime x6 ∧ x3 < (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 < (2 : ℕ) * x3 ∧ (1 : ℕ) < x3 - x6 ∧ x3 < (x3 - x6).minFac ^ (5 : ℕ)}.card ≤ ↑{x6 ∈ {x6 ∈ Finset.range x3 | Nat.Prime x6 ∧ x3 < (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 < (2 : ℕ) * x3 ∧ (1 : ℕ) < x3 - x6 ∧ x3 < (x3 - x6).minFac ^ (5 : ℕ)} | Odd (ArithmeticFunction.cardFactors (x3 - x6))}.card)
    (h₂ : (0 : ℝ) < (1 / 10 : ℝ) ∧ (1 / 10 : ℝ) < (1 / 5 : ℝ)) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 / 5 : ℝ) ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → Even x3 → ((3 / 10 : ℝ) + x1) * ↑{x6 ∈ Finset.range x3 | Nat.Prime x6 ∧ x3 < (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 < (2 : ℕ) * x3 ∧ (1 : ℕ) < x3 - x6 ∧ x3 < (x3 - x6).minFac ^ (5 : ℕ)}.card ≤ ↑{x6 ∈ {x6 ∈ Finset.range x3 | Nat.Prime x6 ∧ x3 < (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 < (2 : ℕ) * x3 ∧ (1 : ℕ) < x3 - x6 ∧ x3 < (x3 - x6).minFac ^ (5 : ℕ)} | Odd (ArithmeticFunction.cardFactors (x3 - x6))}.card) := by
  exact ⟨(1 / 10 : ℝ), h₂.1, h₂.2, h₁⟩

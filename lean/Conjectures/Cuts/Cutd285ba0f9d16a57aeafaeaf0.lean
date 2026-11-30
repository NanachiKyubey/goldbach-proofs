import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

-- child 1 zh: 小范围：对每个不超过 0 的 x1，结论的其余条件成立。
-- child 1 en: Small range: for every x1 at most 0, the remaining conditions hold.
-- child 2 zh: 大范围：对每个大于 0 的 x1，结论的其余条件成立。
-- child 2 en: Large range: for every x1 above 0, the remaining conditions hold.

theorem Conjectures.Cuts.Cutd285ba0f9d16a57aeafaeaf0
    (h₁ : ∀ (x1 : ℕ), x1 ≤ (0 : ℕ) → ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → ↑{x5 ∈ Finset.Ioc (x3 / (2 : ℕ)) ((3 : ℕ) * x3 / (4 : ℕ)) | Even x5 ∧ ¬∃ x6 ∈ Finset.range (x5 + (1 : ℕ)), Nat.Prime x6 ∧ Nat.Prime (x5 - x6) ∧ x5 - x6 < x6 ∧ (x6 - (x5 - x6)) ^ (2 : ℕ) ≤ x5 ∧ (x6 - (x5 - x6) + (1 : ℕ)).primeFactorsList.length ≤ (3 : ℕ)}.card * Real.log ↑x3 ^ x1 ≤ (1 / 2 : ℝ) * ↑x3)
    (h₂ : ∀ (x1 : ℕ), (0 : ℕ) < x1 → ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → ↑{x5 ∈ Finset.Ioc (x3 / (2 : ℕ)) ((3 : ℕ) * x3 / (4 : ℕ)) | Even x5 ∧ ¬∃ x6 ∈ Finset.range (x5 + (1 : ℕ)), Nat.Prime x6 ∧ Nat.Prime (x5 - x6) ∧ x5 - x6 < x6 ∧ (x6 - (x5 - x6)) ^ (2 : ℕ) ≤ x5 ∧ (x6 - (x5 - x6) + (1 : ℕ)).primeFactorsList.length ≤ (3 : ℕ)}.card * Real.log ↑x3 ^ x1 ≤ (1 / 2 : ℝ) * ↑x3) :
    (∀ (x1 : ℕ), ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → ↑{x5 ∈ Finset.Ioc (x3 / (2 : ℕ)) ((3 : ℕ) * x3 / (4 : ℕ)) | Even x5 ∧ ¬∃ x6 ∈ Finset.range (x5 + (1 : ℕ)), Nat.Prime x6 ∧ Nat.Prime (x5 - x6) ∧ x5 - x6 < x6 ∧ (x6 - (x5 - x6)) ^ (2 : ℕ) ≤ x5 ∧ (x6 - (x5 - x6) + (1 : ℕ)).primeFactorsList.length ≤ (3 : ℕ)}.card * Real.log ↑x3 ^ x1 ≤ (1 / 2 : ℝ) * ↑x3) := by
  intro x1
  by_cases hB : x1 ≤ (0 : ℕ)
  · exact h₁ x1 hB
  · exact h₂ x1 (by omega)

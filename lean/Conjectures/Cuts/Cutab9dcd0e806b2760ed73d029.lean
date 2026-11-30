import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Prime.Basic

-- child 1 zh: 小范围：在原有三个假设之外再加 x1 ≤ 10^19，即 4·10^18 < x1 ≤ 10^19 且 30 | x1 时结论成立。
-- child 1 en: Small range: the same hypotheses plus x1 ≤ 10^19, i.e. for 4·10^18 < x1 ≤ 10^19 with 30 | x1.
-- child 2 zh: 大范围：在原有三个假设之外再加 10^19 ≤ x1 时结论成立。
-- child 2 en: Large range: the same hypotheses plus 10^19 ≤ x1.

theorem Conjectures.Cuts.Cutab9dcd0e806b2760ed73d029
    (h₁ : ∀ (x1 : ℕ), (4000000000000000000 : ℕ) < x1 → (30 : ℕ) ∣ x1 → ↑x1 < Real.exp (Real.exp (19 / 5 : ℝ)) → x1 ≤ (10 : ℕ) ^ (19 : ℕ) → (∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧ x5 + x6 = x1) ∨ ∃ (x5 : ℕ) (x6 : ℕ) (x7 : ℕ) (x8 : ℕ) (x9 : ℕ) (x10 : ℕ), x5 ≠ x8 ∧ (Nat.Prime x5 ∧ Nat.Prime x6 ∧ Nat.Prime x7 ∧ x6 < x7 ∧ ¬x6 ∣ x1 ∧ x1 < x6 ^ (3 : ℕ) ∧ x1 = x5 + x6 * x7) ∧ Nat.Prime x8 ∧ Nat.Prime x9 ∧ Nat.Prime x10 ∧ x9 < x10 ∧ ¬x9 ∣ x1 ∧ x1 < x9 ^ (3 : ℕ) ∧ x1 = x8 + x9 * x10)
    (h₂ : ∀ (x1 : ℕ), (4000000000000000000 : ℕ) < x1 → (30 : ℕ) ∣ x1 → ↑x1 < Real.exp (Real.exp (19 / 5 : ℝ)) → (10 : ℕ) ^ (19 : ℕ) ≤ x1 → (∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧ x5 + x6 = x1) ∨ ∃ (x5 : ℕ) (x6 : ℕ) (x7 : ℕ) (x8 : ℕ) (x9 : ℕ) (x10 : ℕ), x5 ≠ x8 ∧ (Nat.Prime x5 ∧ Nat.Prime x6 ∧ Nat.Prime x7 ∧ x6 < x7 ∧ ¬x6 ∣ x1 ∧ x1 < x6 ^ (3 : ℕ) ∧ x1 = x5 + x6 * x7) ∧ Nat.Prime x8 ∧ Nat.Prime x9 ∧ Nat.Prime x10 ∧ x9 < x10 ∧ ¬x9 ∣ x1 ∧ x1 < x9 ^ (3 : ℕ) ∧ x1 = x8 + x9 * x10) :
    (∀ (x1 : ℕ), (4000000000000000000 : ℕ) < x1 → (30 : ℕ) ∣ x1 → ↑x1 < Real.exp (Real.exp (19 / 5 : ℝ)) → (∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧ x5 + x6 = x1) ∨ ∃ (x5 : ℕ) (x6 : ℕ) (x7 : ℕ) (x8 : ℕ) (x9 : ℕ) (x10 : ℕ), x5 ≠ x8 ∧ (Nat.Prime x5 ∧ Nat.Prime x6 ∧ Nat.Prime x7 ∧ x6 < x7 ∧ ¬x6 ∣ x1 ∧ x1 < x6 ^ (3 : ℕ) ∧ x1 = x5 + x6 * x7) ∧ Nat.Prime x8 ∧ Nat.Prime x9 ∧ Nat.Prime x10 ∧ x9 < x10 ∧ ¬x9 ∣ x1 ∧ x1 < x9 ^ (3 : ℕ) ∧ x1 = x8 + x9 * x10) := by
  intro x1 hbig hdiv hlog
  by_cases hcut : x1 ≤ (10 : ℕ) ^ (19 : ℕ)
  · exact h₁ x1 hbig hdiv hlog hcut
  · exact h₂ x1 hbig hdiv hlog (le_of_lt (lt_of_not_ge hcut))

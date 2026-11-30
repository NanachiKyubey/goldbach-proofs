import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

-- child 1 zh: 小范围：对每个不超过 20 的 x1，结论的其余条件成立。
-- child 1 en: Small range: for every x1 at most 20, the remaining conditions hold.
-- child 2 zh: 大范围：对每个大于 20 的 x1，结论的其余条件成立。
-- child 2 en: Large range: for every x1 above 20, the remaining conditions hold.

theorem Conjectures.Cuts.Cutd88c3890049685caba9affef
    (h₁ : ∀ (x1 : ℕ), x1 ≤ (20 : ℕ) → (4000000000000000000 : ℕ) < x1 → (30 : ℕ) ∣ x1 → ↑x1 < Real.exp (Real.exp (19 / 5 : ℝ)) → (∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧ x5 + x6 = x1) ∨ ∃ (x5 : ℕ) (x6 : ℕ) (x7 : ℕ) (x8 : ℕ) (x9 : ℕ) (x10 : ℕ), x5 ≠ x8 ∧ (Nat.Prime x5 ∧ Nat.Prime x6 ∧ Nat.Prime x7 ∧ x6 < x7 ∧ ¬x6 ∣ x1 ∧ x1 < x6 ^ (3 : ℕ) ∧ x1 = x5 + x6 * x7) ∧ Nat.Prime x8 ∧ Nat.Prime x9 ∧ Nat.Prime x10 ∧ x9 < x10 ∧ ¬x9 ∣ x1 ∧ x1 < x9 ^ (3 : ℕ) ∧ x1 = x8 + x9 * x10)
    (h₂ : ∀ (x1 : ℕ), (20 : ℕ) < x1 → (4000000000000000000 : ℕ) < x1 → (30 : ℕ) ∣ x1 → ↑x1 < Real.exp (Real.exp (19 / 5 : ℝ)) → (∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧ x5 + x6 = x1) ∨ ∃ (x5 : ℕ) (x6 : ℕ) (x7 : ℕ) (x8 : ℕ) (x9 : ℕ) (x10 : ℕ), x5 ≠ x8 ∧ (Nat.Prime x5 ∧ Nat.Prime x6 ∧ Nat.Prime x7 ∧ x6 < x7 ∧ ¬x6 ∣ x1 ∧ x1 < x6 ^ (3 : ℕ) ∧ x1 = x5 + x6 * x7) ∧ Nat.Prime x8 ∧ Nat.Prime x9 ∧ Nat.Prime x10 ∧ x9 < x10 ∧ ¬x9 ∣ x1 ∧ x1 < x9 ^ (3 : ℕ) ∧ x1 = x8 + x9 * x10) :
    (∀ (x1 : ℕ), (4000000000000000000 : ℕ) < x1 → (30 : ℕ) ∣ x1 → ↑x1 < Real.exp (Real.exp (19 / 5 : ℝ)) → (∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧ x5 + x6 = x1) ∨ ∃ (x5 : ℕ) (x6 : ℕ) (x7 : ℕ) (x8 : ℕ) (x9 : ℕ) (x10 : ℕ), x5 ≠ x8 ∧ (Nat.Prime x5 ∧ Nat.Prime x6 ∧ Nat.Prime x7 ∧ x6 < x7 ∧ ¬x6 ∣ x1 ∧ x1 < x6 ^ (3 : ℕ) ∧ x1 = x5 + x6 * x7) ∧ Nat.Prime x8 ∧ Nat.Prime x9 ∧ Nat.Prime x10 ∧ x9 < x10 ∧ ¬x9 ∣ x1 ∧ x1 < x9 ^ (3 : ℕ) ∧ x1 = x8 + x9 * x10) := by
  intro x1
  by_cases hB : x1 ≤ (20 : ℕ)
  · exact h₁ x1 hB
  · exact h₂ x1 (by omega)

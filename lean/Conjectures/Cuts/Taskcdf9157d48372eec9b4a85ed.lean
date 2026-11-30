import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

-- At logarithmic exponent zero, the interval length bounds the exceptional count.

theorem Conjectures.Cuts.Taskcdf9157d48372eec9b4a85ed : (∀ x1 ≤ (0 : ℕ), ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → ↑{x6 ∈ Finset.Ioc (x4 / (2 : ℕ)) ((3 : ℕ) * x4 / (4 : ℕ)) | Even x6 ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), Nat.Prime x7 ∧ Nat.Prime (x6 - x7) ∧ x6 - x7 < x7 ∧ (x7 - (x6 - x7)) ^ (2 : ℕ) ≤ x6 ∧ (x7 - (x6 - x7) + (1 : ℕ)).primeFactorsList.length ≤ (3 : ℕ)}.card * Real.log ↑x4 ^ x1 ≤ (1 / 2 : ℝ) * ↑x4) := by
  intro k hk
  have hzero : k = 0 := Nat.eq_zero_of_le_zero hk
  subst k
  refine ⟨0, ?_⟩
  intro X _
  simp only [pow_zero, mul_one]
  have hScaled : 2 * (Finset.Ioc (X / 2) (3 * X / 4)).card ≤ X := by
    rw [Nat.card_Ioc]
    omega
  have hReal : (2 : ℝ) * ((Finset.Ioc (X / 2) (3 * X / 4)).card : ℝ) ≤ (X : ℝ) := by
    exact_mod_cast hScaled
  calc
    _ ≤ ((Finset.Ioc (X / 2) (3 * X / 4)).card : ℝ) := by
      exact_mod_cast Finset.card_filter_le _ _
    _ ≤ _ := by linarith only [hReal]

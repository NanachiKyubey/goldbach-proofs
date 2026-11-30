import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

-- With exponent zero it suffices to count every index in the upper quarter.

theorem Conjectures.Cuts.Task9c088ba6a5332b79d31ddd4a : (∀ x1 ≤ (0 : ℕ), ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → ↑{x6 ∈ Finset.Ioc ((3 : ℕ) * x4 / (4 : ℕ)) x4 | Even x6 ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), Nat.Prime x7 ∧ Nat.Prime (x6 - x7) ∧ x6 - x7 < x7 ∧ (x7 - (x6 - x7)) ^ (2 : ℕ) ≤ x6 ∧ (x7 - (x6 - x7) + (1 : ℕ)).primeFactorsList.length ≤ (3 : ℕ)}.card * Real.log ↑x4 ^ x1 ≤ (1 / 2 : ℝ) * ↑x4) := by
  intro k hk
  have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
  subst k
  refine ⟨2, ?_⟩
  intro X hX
  simp only [pow_zero, mul_one]
  have hSize : 2 * (Finset.Ioc (3 * X / 4) X).card ≤ X := by
    rw [Nat.card_Ioc]
    omega
  have hSizeReal : (2 : ℝ) * ((Finset.Ioc (3 * X / 4) X).card : ℝ) ≤ (X : ℝ) := by
    exact_mod_cast hSize
  calc
    _ ≤ ((Finset.Ioc (3 * X / 4) X).card : ℝ) := by
      exact_mod_cast Finset.card_filter_le _ _
    _ ≤ _ := by linarith only [hSizeReal]

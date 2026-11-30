import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

-- On the bounded range, count all indices in the half interval.

theorem Conjectures.Cuts.Taskfb80edb1430b78548aac2e52 : (∃ (x1 : ℝ) (x2 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), (1 : ℕ) ≤ x3 ∧ ∀ (x4 : ℕ), x3 ≤ x4 → x4 ≤ (1000000 : ℕ) → ↑{x7 ∈ Finset.Icc x4 (x4 + x4 / (2 : ℕ)) | (1 : ℕ) ≤ x7 ∧ ¬∃ x8 ∈ Finset.range ((6 : ℕ) * x7 ^ (3 : ℕ) + (4 : ℕ) + (1 : ℕ)), (Nat.Prime x8 ∧ (x8 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ Nat.Prime ((6 : ℕ) * x7 ^ (3 : ℕ) + (4 : ℕ) - x8) ∧ ((6 : ℕ) * x7 ^ (3 : ℕ) + (4 : ℕ) - x8 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)}.card ≤ x2 * ↑x4 ^ ((1 : ℝ) - x1)) := by
  classical
  refine ⟨1 / 2, 500001, by norm_num, by norm_num, by norm_num, 1, by decide, ?_⟩
  intro n hn hnMax
  have hInterval : (Finset.Icc n (n + n / 2)).card ≤ 500001 := by
    rw [Nat.card_Icc]
    omega
  have hPower : (1 : ℝ) ≤ (n : ℝ) ^ (1 - 1 / 2 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  calc
    _ ≤ ((Finset.Icc n (n + n / 2)).card : ℝ) := by
      exact_mod_cast Finset.card_filter_le _ _
    _ ≤ (500001 : ℝ) := by exact_mod_cast hInterval
    _ ≤ _ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hPower (by norm_num : (0 : ℝ) ≤ 500001)

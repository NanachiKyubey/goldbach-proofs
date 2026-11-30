import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

theorem Conjectures.Cuts.Taskd41277720cf67bc674bbb1a1 : (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℕ), x3 = (0 : ℕ) → ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x8 : ℝ) → √(↑x7 : ℝ) ≤ (↑x8 : ℝ) → (↑{x13 : ℕ | x13 ∈ Finset.Icc (x7 - x8) x7 ∧ Even x13 ∧ ¬∃ (x14 : ℕ) (x15 : ℕ), Nat.Prime x14 ∧ Nat.Prime x15 ∧ Nat.Prime (x15 + (6 : ℕ)) ∧ x14 + x15 = x13}.ncard : ℝ) ≤ x5 * (↑x8 : ℝ) / ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x3) := by
  intro _ _ exponent hzero
  subst exponent
  refine ⟨2, by norm_num, 1, ?_⟩
  intro endpoint width hendpoint hle _ hsqrt
  let window := Finset.Icc (endpoint - width) endpoint
  let exceptions : Set ℕ :=
    {n | n ∈ window ∧ Even n ∧
      ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) ∧ p + q = n}
  have hsubset : exceptions ⊆ (window : Set ℕ) := fun _ hn => hn.1
  -- The square-root lower bound makes the extra endpoint in the closed window affordable.
  have hendpointReal : (1 : ℝ) ≤ endpoint := by exact_mod_cast hendpoint
  have hwidthReal : (1 : ℝ) ≤ width := (Real.one_le_sqrt.mpr hendpointReal).trans hsqrt
  have hwidth : 1 ≤ width := by exact_mod_cast hwidthReal
  have hcount : exceptions.ncard ≤ 2 * width := by
    calc
      exceptions.ncard ≤ window.card := by
        simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard hsubset window.finite_toSet
      _ = endpoint + 1 - (endpoint - width) := Nat.card_Icc (endpoint - width) endpoint
      _ ≤ 2 * width := by omega
  have hcountReal : (exceptions.ncard : ℝ) ≤ 2 * (width : ℝ) := by exact_mod_cast hcount
  simpa only [pow_zero, div_one] using hcountReal

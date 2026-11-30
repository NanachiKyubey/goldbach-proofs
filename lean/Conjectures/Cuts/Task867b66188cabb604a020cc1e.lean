import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

theorem Conjectures.Cuts.Task867b66188cabb604a020cc1e : (∀ (x1 : ℝ), (1 : ℝ) < x1 → (0 : ℝ) < x1 → ∀ (x4 : ℕ), ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x8 : ℝ) → (↑x8 : ℝ) ≤ √(↑x7 : ℝ) → (↑{x13 : ℕ | x13 ∈ Finset.Icc (x7 - x8) x7 ∧ Even x13 ∧ ¬∃ (x14 : ℕ) (x15 : ℕ), Nat.Prime x14 ∧ Nat.Prime x15 ∧ Nat.Prime (x15 + (6 : ℕ)) ∧ x14 + x15 = x13}.ncard : ℝ) ≤ x5 * (↑x8 : ℝ) / ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x4) := by
  intro x1 hx1 hx1pos x4
  refine ⟨1, by norm_num, 2, ?_⟩
  intro x7 x8 h7 h87 hle hsqrt
  have hx7 : (2 : ℝ) ≤ (x7 : ℝ) := by exact_mod_cast h7
  have h1x7 : (1 : ℝ) < (x7 : ℝ) := by linarith
  have hexp : (1 : ℝ) < (7 / 120 : ℝ) + x1 := by linarith
  have hgt : (x7 : ℝ) < (x7 : ℝ) ^ ((7 / 120 : ℝ) + x1) := by
    have h := (Real.rpow_lt_rpow_left_iff h1x7).mpr hexp
    rwa [Real.rpow_one] at h
  have hx8 : (x8 : ℝ) ≤ (x7 : ℝ) := by exact_mod_cast h87
  exact absurd (le_trans hle hx8) (not_le.mpr hgt)

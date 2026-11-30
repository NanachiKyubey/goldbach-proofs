import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Indicator
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

-- child 1 zh: 小范围：存在常数与阈值，使得对每个不超过 1000000 的 x3，结论的其余条件成立。
-- child 1 en: Small range: there are a constant and a threshold such that for every x3 at most 1000000, the remaining conditions hold.
-- child 2 zh: 大范围：存在常数与阈值，使得对每个大于 1000000 的 x3，结论的其余条件成立。
-- child 2 en: Large range: there are a constant and a threshold such that for every x3 above 1000000, the remaining conditions hold.

theorem Conjectures.Cuts.Cut5129df6e3892b12fbbe11b14
    (h₁ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ x3 ≥ x2, x3 ≤ (1000000 : ℕ) → ∃ (x5 : Finset ℕ), ↑x5.card ≤ x1 * ↑x3 ^ (4 / 7 : ℝ) ∧ ∀ x6 ∈ {x7 ∈ Finset.Icc x3 ((2 : ℕ) * x3) | Even x7 ∧ (2 : ℕ) * x7 ≤ (3 : ℕ) * x3}, x6 ∉ x5 → ∃ (x9 : ℕ → ℕ → ℝ), (∀ (x10 x11 : ℕ), (1 / 2 : ℝ) ≤ x9 x10 x11 ∧ x9 x10 x11 ≤ (2 : ℝ)) ∧ -(3 / 4 : ℝ) * ↑x6 ≤ (∫ (x10 : ℝ) in (0 : ℝ)..(1 : ℝ), {x11 : ℝ | ∃ (x12 : ℕ) (x13 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ) ∧ x13 ≤ x12 ∧ x13.Coprime x12 ∧ |x11 - ↑x13 / ↑x12| ≤ x9 x12 x13 * ↑(Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ)) / (↑x12 * ↑x6)}ᶜ.indicator (fun (x11 : ℝ) => (∑ x12 ∈ Finset.range (x6 + (1 : ℕ)), ↑(if Nat.Prime x12 then Real.log ↑x12 else (0 : ℝ)) * Complex.exp (↑((2 : ℝ) * Real.pi * (↑x12 * x11)) * Complex.I)) ^ (2 : ℕ) * Complex.exp (↑((2 : ℝ) * Real.pi * (-↑x6 * x11)) * Complex.I)) x10).re)
    (h₂ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ x3 ≥ x2, (1000000 : ℕ) < x3 → ∃ (x5 : Finset ℕ), ↑x5.card ≤ x1 * ↑x3 ^ (4 / 7 : ℝ) ∧ ∀ x6 ∈ {x7 ∈ Finset.Icc x3 ((2 : ℕ) * x3) | Even x7 ∧ (2 : ℕ) * x7 ≤ (3 : ℕ) * x3}, x6 ∉ x5 → ∃ (x9 : ℕ → ℕ → ℝ), (∀ (x10 x11 : ℕ), (1 / 2 : ℝ) ≤ x9 x10 x11 ∧ x9 x10 x11 ≤ (2 : ℝ)) ∧ -(3 / 4 : ℝ) * ↑x6 ≤ (∫ (x10 : ℝ) in (0 : ℝ)..(1 : ℝ), {x11 : ℝ | ∃ (x12 : ℕ) (x13 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ) ∧ x13 ≤ x12 ∧ x13.Coprime x12 ∧ |x11 - ↑x13 / ↑x12| ≤ x9 x12 x13 * ↑(Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ)) / (↑x12 * ↑x6)}ᶜ.indicator (fun (x11 : ℝ) => (∑ x12 ∈ Finset.range (x6 + (1 : ℕ)), ↑(if Nat.Prime x12 then Real.log ↑x12 else (0 : ℝ)) * Complex.exp (↑((2 : ℝ) * Real.pi * (↑x12 * x11)) * Complex.I)) ^ (2 : ℕ) * Complex.exp (↑((2 : ℝ) * Real.pi * (-↑x6 * x11)) * Complex.I)) x10).re) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ x3 ≥ x2, ∃ (x5 : Finset ℕ), ↑x5.card ≤ x1 * ↑x3 ^ (4 / 7 : ℝ) ∧ ∀ x6 ∈ {x7 ∈ Finset.Icc x3 ((2 : ℕ) * x3) | Even x7 ∧ (2 : ℕ) * x7 ≤ (3 : ℕ) * x3}, x6 ∉ x5 → ∃ (x9 : ℕ → ℕ → ℝ), (∀ (x10 x11 : ℕ), (1 / 2 : ℝ) ≤ x9 x10 x11 ∧ x9 x10 x11 ≤ (2 : ℝ)) ∧ -(3 / 4 : ℝ) * ↑x6 ≤ (∫ (x10 : ℝ) in (0 : ℝ)..(1 : ℝ), {x11 : ℝ | ∃ (x12 : ℕ) (x13 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ) ∧ x13 ≤ x12 ∧ x13.Coprime x12 ∧ |x11 - ↑x13 / ↑x12| ≤ x9 x12 x13 * ↑(Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ)) / (↑x12 * ↑x6)}ᶜ.indicator (fun (x11 : ℝ) => (∑ x12 ∈ Finset.range (x6 + (1 : ℕ)), ↑(if Nat.Prime x12 then Real.log ↑x12 else (0 : ℝ)) * Complex.exp (↑((2 : ℝ) * Real.pi * (↑x12 * x11)) * Complex.I)) ^ (2 : ℕ) * Complex.exp (↑((2 : ℝ) * Real.pi * (-↑x6 * x11)) * Complex.I)) x10).re) := by
  obtain ⟨a, ha0, a2, ha⟩ := h₁
  obtain ⟨b, hb0, b2, hb⟩ := h₂
  refine ⟨max a b, lt_of_lt_of_le ha0 (le_max_left a b), max a2 b2, ?_⟩
  intro x3 hx
  by_cases hB : x3 ≤ (1000000 : ℕ)
  · obtain ⟨x5, hcard, htail⟩ := ha x3 (le_trans (le_max_left a2 b2) hx) hB
    exact ⟨x5, le_trans hcard (mul_le_mul_of_nonneg_right (le_max_left a b) (Real.rpow_nonneg (Nat.cast_nonneg x3) _)), htail⟩
  · obtain ⟨x5, hcard, htail⟩ := hb x3 (le_trans (le_max_right a2 b2) hx) (Nat.lt_of_not_le hB)
    exact ⟨x5, le_trans hcard (mul_le_mul_of_nonneg_right (le_max_right a b) (Real.rpow_nonneg (Nat.cast_nonneg x3) _)), htail⟩

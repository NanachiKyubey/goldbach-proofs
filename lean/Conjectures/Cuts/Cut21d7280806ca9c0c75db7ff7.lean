import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

-- cut for L-goldbach-cut-ea2aa443fbc100c13158fab1 : split x2 at (3 : ℕ)

theorem Conjectures.Cuts.Cut21d7280806ca9c0c75db7ff7
    (h₁ : have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑x1 * ↑x2); ∀ (x2 : ℕ), (2 : ℕ) ≤ x2 → x2 ≤ (3 : ℕ) → ∃ (x4 : ℝ) (x5 : ℝ), (0 : ℝ) < x4 ∧ x4 < (1 : ℝ) ∧ (0 : ℝ) < x5 ∧ ∀ (x6 x7 : ℕ), x6 ≤ (4 : ℕ) * x7 → (4 : ℕ) * x7 ≤ (3 : ℕ) * x6 → ∀ (x10 : Finset ℕ), (∀ x11 ∈ x10, Even x11 ∧ ¬∃ (x13 : ℕ) (x14 : ℕ), Nat.Prime x13 ∧ Nat.Prime x14 ∧ x13 + x14 = x11) → ‖∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), (∫ (x13 : ℝ) in (0 : ℝ)..(1 : ℝ), (∏ x14 ∈ Finset.range x6, ((1 : ℂ) + x1 (x2 ^ x14) x12 * x1 (1 : ℕ) x13)) * Star.star (x1 x7 x13)) * Star.star (∑ x13 ∈ x10, x1 x13 x12)‖ ≤ x5 * ((1 : ℝ) + ↑(x6.choose x7)) ^ ((1 : ℝ) - x4))
    (h₂ : have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑x1 * ↑x2); ∀ (x2 : ℕ), (2 : ℕ) ≤ x2 → (3 : ℕ) ≤ x2 → ∃ (x4 : ℝ) (x5 : ℝ), (0 : ℝ) < x4 ∧ x4 < (1 : ℝ) ∧ (0 : ℝ) < x5 ∧ ∀ (x6 x7 : ℕ), x6 ≤ (4 : ℕ) * x7 → (4 : ℕ) * x7 ≤ (3 : ℕ) * x6 → ∀ (x10 : Finset ℕ), (∀ x11 ∈ x10, Even x11 ∧ ¬∃ (x13 : ℕ) (x14 : ℕ), Nat.Prime x13 ∧ Nat.Prime x14 ∧ x13 + x14 = x11) → ‖∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), (∫ (x13 : ℝ) in (0 : ℝ)..(1 : ℝ), (∏ x14 ∈ Finset.range x6, ((1 : ℂ) + x1 (x2 ^ x14) x12 * x1 (1 : ℕ) x13)) * Star.star (x1 x7 x13)) * Star.star (∑ x13 ∈ x10, x1 x13 x12)‖ ≤ x5 * ((1 : ℝ) + ↑(x6.choose x7)) ^ ((1 : ℝ) - x4)) :
    (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑x1 * ↑x2); ∀ (x2 : ℕ), (2 : ℕ) ≤ x2 → ∃ (x4 : ℝ) (x5 : ℝ), (0 : ℝ) < x4 ∧ x4 < (1 : ℝ) ∧ (0 : ℝ) < x5 ∧ ∀ (x6 x7 : ℕ), x6 ≤ (4 : ℕ) * x7 → (4 : ℕ) * x7 ≤ (3 : ℕ) * x6 → ∀ (x10 : Finset ℕ), (∀ x11 ∈ x10, Even x11 ∧ ¬∃ (x13 : ℕ) (x14 : ℕ), Nat.Prime x13 ∧ Nat.Prime x14 ∧ x13 + x14 = x11) → ‖∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), (∫ (x13 : ℝ) in (0 : ℝ)..(1 : ℝ), (∏ x14 ∈ Finset.range x6, ((1 : ℂ) + x1 (x2 ^ x14) x12 * x1 (1 : ℕ) x13)) * Star.star (x1 x7 x13)) * Star.star (∑ x13 ∈ x10, x1 x13 x12)‖ ≤ x5 * ((1 : ℝ) + ↑(x6.choose x7)) ^ ((1 : ℝ) - x4)) := by
  dsimp only
  intro x2 h1
  by_cases hcut : x2 ≤ (3 : ℕ)
  · exact h₁ x2 h1 hcut
  · exact h₂ x2 h1 (le_of_lt (lt_of_not_ge hcut))

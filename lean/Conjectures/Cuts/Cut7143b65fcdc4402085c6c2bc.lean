import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

-- cut for L-goldbach-cut-4d8a6ad934837754ddc97001 : split x2 at (3 : ℕ)

theorem Conjectures.Cuts.Cut7143b65fcdc4402085c6c2bc
    (h₁ : have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp ((2 : ℂ) * (↑Real.pi : ℂ) * Complex.I * (↑x1 : ℂ) * (↑x2 : ℂ)); ∀ (x2 : ℕ), (2 : ℕ) ≤ x2 → x2 ≤ (3 : ℕ) → ∃ (x4 : ℝ) (x5 : ℝ), (0 : ℝ) < x4 ∧ x4 < (1 : ℝ) ∧ (0 : ℝ) < x5 ∧ ∀ (x6 : ℕ) (x7 : ℕ → Finset ℕ), (∀ x8 < x6, x7 x8 ⊆ Finset.range x2 ∧ (2 : ℕ) ≤ (x7 x8).card) → ∀ (x9 : Finset ℕ), (∀ x10 ∈ x9, Even x10 ∧ ¬∃ (x12 : ℕ) (x13 : ℕ), Nat.Prime x12 ∧ Nat.Prime x13 ∧ x12 + x13 = x10) → ‖∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), (∏ x12 : Fin x6, ∑ x13 ∈ x7 (↑x12 : ℕ), x1 (x13 * x2 ^ (↑x12 : ℕ)) x11) * Star.star (∑ x12 ∈ x9, x1 x12 x11)‖ ≤ x5 * ((1 : ℝ) + (↑(∏ x11 : Fin x6, (x7 (↑x11 : ℕ)).card) : ℝ)) ^ ((1 : ℝ) - x4))
    (h₂ : have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp ((2 : ℂ) * (↑Real.pi : ℂ) * Complex.I * (↑x1 : ℂ) * (↑x2 : ℂ)); ∀ (x2 : ℕ), (2 : ℕ) ≤ x2 → (3 : ℕ) ≤ x2 → ∃ (x4 : ℝ) (x5 : ℝ), (0 : ℝ) < x4 ∧ x4 < (1 : ℝ) ∧ (0 : ℝ) < x5 ∧ ∀ (x6 : ℕ) (x7 : ℕ → Finset ℕ), (∀ x8 < x6, x7 x8 ⊆ Finset.range x2 ∧ (2 : ℕ) ≤ (x7 x8).card) → ∀ (x9 : Finset ℕ), (∀ x10 ∈ x9, Even x10 ∧ ¬∃ (x12 : ℕ) (x13 : ℕ), Nat.Prime x12 ∧ Nat.Prime x13 ∧ x12 + x13 = x10) → ‖∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), (∏ x12 : Fin x6, ∑ x13 ∈ x7 (↑x12 : ℕ), x1 (x13 * x2 ^ (↑x12 : ℕ)) x11) * Star.star (∑ x12 ∈ x9, x1 x12 x11)‖ ≤ x5 * ((1 : ℝ) + (↑(∏ x11 : Fin x6, (x7 (↑x11 : ℕ)).card) : ℝ)) ^ ((1 : ℝ) - x4)) :
    (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp ((2 : ℂ) * (↑Real.pi : ℂ) * Complex.I * (↑x1 : ℂ) * (↑x2 : ℂ)); ∀ (x2 : ℕ), (2 : ℕ) ≤ x2 → ∃ (x4 : ℝ) (x5 : ℝ), (0 : ℝ) < x4 ∧ x4 < (1 : ℝ) ∧ (0 : ℝ) < x5 ∧ ∀ (x6 : ℕ) (x7 : ℕ → Finset ℕ), (∀ x8 < x6, x7 x8 ⊆ Finset.range x2 ∧ (2 : ℕ) ≤ (x7 x8).card) → ∀ (x9 : Finset ℕ), (∀ x10 ∈ x9, Even x10 ∧ ¬∃ (x12 : ℕ) (x13 : ℕ), Nat.Prime x12 ∧ Nat.Prime x13 ∧ x12 + x13 = x10) → ‖∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), (∏ x12 : Fin x6, ∑ x13 ∈ x7 (↑x12 : ℕ), x1 (x13 * x2 ^ (↑x12 : ℕ)) x11) * Star.star (∑ x12 ∈ x9, x1 x12 x11)‖ ≤ x5 * ((1 : ℝ) + (↑(∏ x11 : Fin x6, (x7 (↑x11 : ℕ)).card) : ℝ)) ^ ((1 : ℝ) - x4)) := by
  dsimp only
  intro x2 h1
  by_cases hcut : x2 ≤ (3 : ℕ)
  · exact h₁ x2 h1 hcut
  · exact h₂ x2 h1 (le_of_lt (lt_of_not_ge hcut))

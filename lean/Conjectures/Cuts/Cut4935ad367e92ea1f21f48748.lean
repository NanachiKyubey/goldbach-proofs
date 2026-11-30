import Mathlib

/-!
# Cut of `L-goldbach-cut-5c3ff4bc55792cbba5684975`

The frozen statement is split over the size of its outer parameter: the small
range carries the content, the large range is the tail.  The two halves cover every value of the
parameter and the conclusion is passed through unchanged, so each half stands on its own.

* `h₁` (small parameter: 0 < x ≤ 1)
* `h₂` (large parameter: x > 1)

Sources: the task statement and the plain statement of the task.  No outside proof modules are
imported; the assembly is a case split on `x ≤ 1`.
-/

-- child 1 zh: 参数 0 < x ≤ 1 的情形。
-- child 1 en: small parameter: 0 < x ≤ 1
-- child 2 zh: 参数 x > 1 的情形。
-- child 2 en: large parameter: x > 1

theorem Conjectures.Cuts.Cut4935ad367e92ea1f21f48748
    (h₁ : ∀ (x1 : ℝ),   (0 : ℝ) < x1 → x1 ≤ (1 : ℝ) →     ∃ (x3 : ℕ),       ∀ (x4 : ℕ),         x3 ≤ x4 →           Even x4 →             have x7 : ℕ := ⌊(↑x4 : ℝ) ^ (1 / 3 : ℝ)⌋₊;             have x8 : ℕ := Max.max x7 ⌊(↑x4 : ℝ) ^ (5 / 12 : ℝ)⌋₊;             have x9 : ℕ := (256 : ℕ) * x7 * Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ);             have x10 : ℕ → Set ℝ := fun (x10 : ℕ) => {x11 : ℝ | ∃ (x12 : ℕ) (x13 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ x10 ∧ x13 ≤ x12 ∧ x13.Coprime x12 ∧ |x11 - (↑x13 : ℝ) / (↑x12 : ℝ)| ≤ (↑x9 : ℝ) / ((↑x12 : ℝ) * (↑x4 : ℝ))};             have x11 : ℕ := ⌊(↑x4 : ℝ) ^ (1 / 16 : ℝ)⌋₊;             have x12 : ℕ := ⌊(↑x4 : ℝ) ^ (1 / 4 : ℝ)⌋₊;             have x13 : ℕ → ℝ := fun (x13 : ℕ) => ∑ x14 ∈ x13.divisors with x12 < x14 ∧ x14 ≤ x7 ∧ x11 < x13 / x14, (∑ x15 ∈ x14.divisors with x11 < x15, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x15) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x13 / x14);             have x14 : ℝ → ℂ := fun (x14 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x14) : ℂ) * Complex.I);             have x15 : ℝ → ℂ := fun (x15 : ℝ) => ∑ x16 ∈ Finset.range (x4 + (1 : ℕ)), (↑(x13 x16) : ℂ) * x14 ((↑x16 : ℝ) * x15);             ‖intervalIntegral ((x10 x8)ᶜ.indicator fun (x16 : ℝ) => x15 x16 * x15 x16 * x14 (-(↑x4 : ℝ) * x16)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume‖ ≤ x1 * (↑x4 : ℝ))
    (h₂ : ∀ (x1 : ℝ),   (0 : ℝ) < x1 → (1 : ℝ) < x1 →     ∃ (x3 : ℕ),       ∀ (x4 : ℕ),         x3 ≤ x4 →           Even x4 →             have x7 : ℕ := ⌊(↑x4 : ℝ) ^ (1 / 3 : ℝ)⌋₊;             have x8 : ℕ := Max.max x7 ⌊(↑x4 : ℝ) ^ (5 / 12 : ℝ)⌋₊;             have x9 : ℕ := (256 : ℕ) * x7 * Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ);             have x10 : ℕ → Set ℝ := fun (x10 : ℕ) => {x11 : ℝ | ∃ (x12 : ℕ) (x13 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ x10 ∧ x13 ≤ x12 ∧ x13.Coprime x12 ∧ |x11 - (↑x13 : ℝ) / (↑x12 : ℝ)| ≤ (↑x9 : ℝ) / ((↑x12 : ℝ) * (↑x4 : ℝ))};             have x11 : ℕ := ⌊(↑x4 : ℝ) ^ (1 / 16 : ℝ)⌋₊;             have x12 : ℕ := ⌊(↑x4 : ℝ) ^ (1 / 4 : ℝ)⌋₊;             have x13 : ℕ → ℝ := fun (x13 : ℕ) => ∑ x14 ∈ x13.divisors with x12 < x14 ∧ x14 ≤ x7 ∧ x11 < x13 / x14, (∑ x15 ∈ x14.divisors with x11 < x15, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x15) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x13 / x14);             have x14 : ℝ → ℂ := fun (x14 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x14) : ℂ) * Complex.I);             have x15 : ℝ → ℂ := fun (x15 : ℝ) => ∑ x16 ∈ Finset.range (x4 + (1 : ℕ)), (↑(x13 x16) : ℂ) * x14 ((↑x16 : ℝ) * x15);             ‖intervalIntegral ((x10 x8)ᶜ.indicator fun (x16 : ℝ) => x15 x16 * x15 x16 * x14 (-(↑x4 : ℝ) * x16)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume‖ ≤ x1 * (↑x4 : ℝ)) :
    (∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∃ (x3 : ℕ),       ∀ (x4 : ℕ),         x3 ≤ x4 →           Even x4 →             have x7 : ℕ := ⌊(↑x4 : ℝ) ^ (1 / 3 : ℝ)⌋₊;             have x8 : ℕ := Max.max x7 ⌊(↑x4 : ℝ) ^ (5 / 12 : ℝ)⌋₊;             have x9 : ℕ := (256 : ℕ) * x7 * Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ);             have x10 : ℕ → Set ℝ := fun (x10 : ℕ) => {x11 : ℝ | ∃ (x12 : ℕ) (x13 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ x10 ∧ x13 ≤ x12 ∧ x13.Coprime x12 ∧ |x11 - (↑x13 : ℝ) / (↑x12 : ℝ)| ≤ (↑x9 : ℝ) / ((↑x12 : ℝ) * (↑x4 : ℝ))};             have x11 : ℕ := ⌊(↑x4 : ℝ) ^ (1 / 16 : ℝ)⌋₊;             have x12 : ℕ := ⌊(↑x4 : ℝ) ^ (1 / 4 : ℝ)⌋₊;             have x13 : ℕ → ℝ := fun (x13 : ℕ) => ∑ x14 ∈ x13.divisors with x12 < x14 ∧ x14 ≤ x7 ∧ x11 < x13 / x14, (∑ x15 ∈ x14.divisors with x11 < x15, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x15) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x13 / x14);             have x14 : ℝ → ℂ := fun (x14 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x14) : ℂ) * Complex.I);             have x15 : ℝ → ℂ := fun (x15 : ℝ) => ∑ x16 ∈ Finset.range (x4 + (1 : ℕ)), (↑(x13 x16) : ℂ) * x14 ((↑x16 : ℝ) * x15);             ‖intervalIntegral ((x10 x8)ᶜ.indicator fun (x16 : ℝ) => x15 x16 * x15 x16 * x14 (-(↑x4 : ℝ) * x16)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume‖ ≤ x1 * (↑x4 : ℝ)) := by
  intro x1 hpos
  by_cases hle : x1 ≤ (1 : ℝ)
  · exact h₁ x1 hpos hle
  · exact h₂ x1 hpos (lt_of_not_ge hle)

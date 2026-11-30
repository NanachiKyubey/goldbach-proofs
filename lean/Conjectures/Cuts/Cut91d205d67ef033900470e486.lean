import Mathlib

/-!
# Cut of L-goldbach-cut-c3dda1d93c025e50695754b6

The frozen claim bounds the real part of a weighted major integral by eps*n/4.
An absolute-value bound splits exactly into an upper one-sided estimate and a
lower one-sided estimate; the two sides come from different analytic inputs,
so the split isolates two bottlenecks instead of restating the claim.
-/

-- child 1 zh: 单侧上界：该加权主积分的实部不超过 eps n / 4。
-- child 1 en: One-sided upper bound: the real part of the weighted major integral is at most eps n / 4.
-- child 2 zh: 单侧下界：同一实部不小于负的 eps n / 4。
-- child 2 en: One-sided lower bound: the same real part is at least minus eps n / 4.

theorem Conjectures.Cuts.Cut91d205d67ef033900470e486
    (h1 : (∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∃ (x3 : ℕ),       ∀ (x4 : ℕ),         x3 ≤ x4 →           Even x4 →             have x7 : ℕ := ⌊(↑x4 : ℝ) ^ (1 / 16 : ℝ)⌋₊;             have x8 : ℕ := ⌊(↑x4 : ℝ) ^ (1 / 3 : ℝ)⌋₊;             have x9 : ℝ → ℂ := fun (x9 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x9) : ℂ) * Complex.I);             have x10 : (ℕ → ℝ) → ℝ → ℂ := fun (x10 : ℕ → ℝ) (x11 : ℝ) => ∑ x12 ∈ Finset.range (x4 + (1 : ℕ)), (↑(x10 x12) : ℂ) * x9 ((↑x12 : ℝ) * x11);             have x11 : Set ℝ := {x11 : ℝ | ∃ (x12 : ℕ) (x13 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ x8 ∧ x13 ≤ x12 ∧ x13.Coprime x12 ∧ |x11 - (↑x13 : ℝ) / (↑x12 : ℝ)| ≤ (↑((256 : ℕ) * x8 * Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x12 : ℝ) * (↑x4 : ℝ))};             have x12 : ℕ → ℝ := fun (x12 : ℕ) => ∑ x13 ∈ x12.divisors with ⌊(↑x4 : ℝ) ^ (1 / 4 : ℝ)⌋₊ < x13 ∧ x13 ≤ x8 ∧ x7 < x12 / x13, (∑ x14 ∈ x13.divisors with x7 < x14, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x14) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x12 / x13);             have x13 : ℕ → ℝ := fun (x13 : ℕ) => ∑ x14 ∈ x13.divisors with x8 < x14 ∧ x14 ≤ ⌊(↑x4 : ℝ) ^ (2 / 3 : ℝ)⌋₊ ∧ x7 < x13 / x14, (∑ x15 ∈ x14.divisors with x7 < x15, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x15) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x13 / x14);             (∫ (x14 : ℝ) in (0 : ℝ)..(1 / 2 : ℝ), x11ᶜ.indicator (fun (x15 : ℝ) => x10 x12 x15 * x10 x13 x15 * x9 (-(↑x4 : ℝ) * x15)) x14).re ≤ x1 * (↑x4 : ℝ) / (4 : ℝ)))
    (h2 : (∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∃ (x3 : ℕ),       ∀ (x4 : ℕ),         x3 ≤ x4 →           Even x4 →             have x7 : ℕ := ⌊(↑x4 : ℝ) ^ (1 / 16 : ℝ)⌋₊;             have x8 : ℕ := ⌊(↑x4 : ℝ) ^ (1 / 3 : ℝ)⌋₊;             have x9 : ℝ → ℂ := fun (x9 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x9) : ℂ) * Complex.I);             have x10 : (ℕ → ℝ) → ℝ → ℂ := fun (x10 : ℕ → ℝ) (x11 : ℝ) => ∑ x12 ∈ Finset.range (x4 + (1 : ℕ)), (↑(x10 x12) : ℂ) * x9 ((↑x12 : ℝ) * x11);             have x11 : Set ℝ := {x11 : ℝ | ∃ (x12 : ℕ) (x13 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ x8 ∧ x13 ≤ x12 ∧ x13.Coprime x12 ∧ |x11 - (↑x13 : ℝ) / (↑x12 : ℝ)| ≤ (↑((256 : ℕ) * x8 * Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x12 : ℝ) * (↑x4 : ℝ))};             have x12 : ℕ → ℝ := fun (x12 : ℕ) => ∑ x13 ∈ x12.divisors with ⌊(↑x4 : ℝ) ^ (1 / 4 : ℝ)⌋₊ < x13 ∧ x13 ≤ x8 ∧ x7 < x12 / x13, (∑ x14 ∈ x13.divisors with x7 < x14, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x14) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x12 / x13);             have x13 : ℕ → ℝ := fun (x13 : ℕ) => ∑ x14 ∈ x13.divisors with x8 < x14 ∧ x14 ≤ ⌊(↑x4 : ℝ) ^ (2 / 3 : ℝ)⌋₊ ∧ x7 < x13 / x14, (∑ x15 ∈ x14.divisors with x7 < x15, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x15) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x13 / x14);             -(x1 * (↑x4 : ℝ) / (4 : ℝ)) ≤ (∫ (x14 : ℝ) in (0 : ℝ)..(1 / 2 : ℝ), x11ᶜ.indicator (fun (x15 : ℝ) => x10 x12 x15 * x10 x13 x15 * x9 (-(↑x4 : ℝ) * x15)) x14).re)) :
    (∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∃ (x3 : ℕ),       ∀ (x4 : ℕ),         x3 ≤ x4 →           Even x4 →             have x7 : ℕ := ⌊(↑x4 : ℝ) ^ (1 / 16 : ℝ)⌋₊;             have x8 : ℕ := ⌊(↑x4 : ℝ) ^ (1 / 3 : ℝ)⌋₊;             have x9 : ℝ → ℂ := fun (x9 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x9) : ℂ) * Complex.I);             have x10 : (ℕ → ℝ) → ℝ → ℂ := fun (x10 : ℕ → ℝ) (x11 : ℝ) => ∑ x12 ∈ Finset.range (x4 + (1 : ℕ)), (↑(x10 x12) : ℂ) * x9 ((↑x12 : ℝ) * x11);             have x11 : Set ℝ := {x11 : ℝ | ∃ (x12 : ℕ) (x13 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ x8 ∧ x13 ≤ x12 ∧ x13.Coprime x12 ∧ |x11 - (↑x13 : ℝ) / (↑x12 : ℝ)| ≤ (↑((256 : ℕ) * x8 * Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x12 : ℝ) * (↑x4 : ℝ))};             have x12 : ℕ → ℝ := fun (x12 : ℕ) => ∑ x13 ∈ x12.divisors with ⌊(↑x4 : ℝ) ^ (1 / 4 : ℝ)⌋₊ < x13 ∧ x13 ≤ x8 ∧ x7 < x12 / x13, (∑ x14 ∈ x13.divisors with x7 < x14, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x14) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x12 / x13);             have x13 : ℕ → ℝ := fun (x13 : ℕ) => ∑ x14 ∈ x13.divisors with x8 < x14 ∧ x14 ≤ ⌊(↑x4 : ℝ) ^ (2 / 3 : ℝ)⌋₊ ∧ x7 < x13 / x14, (∑ x15 ∈ x14.divisors with x7 < x15, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x15) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x13 / x14);             |(∫ (x14 : ℝ) in (0 : ℝ)..(1 / 2 : ℝ), x11ᶜ.indicator (fun (x15 : ℝ) => x10 x12 x15 * x10 x13 x15 * x9 (-(↑x4 : ℝ) * x15)) x14).re| ≤ x1 * (↑x4 : ℝ) / (4 : ℝ)) := by
  intro x1 hx1
  obtain ⟨N1, h1⟩ := h1 x1 hx1
  obtain ⟨N2, h2⟩ := h2 x1 hx1
  refine ⟨max N1 N2, ?_⟩
  intro x4 hx4 hEven
  have hu := h1 x4 (le_trans (le_max_left _ _) hx4) hEven
  have hl := h2 x4 (le_trans (le_max_right _ _) hx4) hEven
  rw [abs_le]
  exact ⟨hl, hu⟩

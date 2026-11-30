import Mathlib

-- child 1 en: Large exponent regime: for every positive exponent above one quarter the bound holds.
-- child 1 zh: 大指数区：正指数大于四分之一时结论成立。
-- child 2 en: Small exponent regime: positive exponents at most one quarter.
-- child 2 zh: 小指数区：正指数不超过四分之一。

theorem Conjectures.Cuts.Cut0652a904e81fdeb148bf15ed
    (h₁ : (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range x1, ↑(ArithmeticFunction.vonMangoldt x3) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x3 * x2) * Complex.I);
      ∀ (x2 : ℝ), (1 / 4 : ℝ) < x2 → ∃ (x4 : ℕ), ∀ (x5 : ℕ), Nat.Prime x5 →
        have x7 : ℕ := x5 ^ (2 : ℕ);
        x4 ≤ x7 ^ (2 : ℕ) → ∀ (x9 : ℤ), x9.natAbs.Coprime x7 →
        ∀ (x11 : ℕ), x7 * x5 < x11 → x11 ≤ x7 ^ (2 : ℕ) → ‖x1 x11 (↑x9 / ↑x7)‖ ≤ ↑(x7 ^ (2 : ℕ)) ^ ((3 / 4 : ℝ) + x2)))
    (h₂ : (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range x1, ↑(ArithmeticFunction.vonMangoldt x3) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x3 * x2) * Complex.I);
      ∀ (x2 : ℝ), (0 : ℝ) < x2 → x2 ≤ (1 / 4 : ℝ) → ∃ (x4 : ℕ), ∀ (x5 : ℕ), Nat.Prime x5 →
        have x7 : ℕ := x5 ^ (2 : ℕ);
        x4 ≤ x7 ^ (2 : ℕ) → ∀ (x9 : ℤ), x9.natAbs.Coprime x7 →
        ∀ (x11 : ℕ), x7 * x5 < x11 → x11 ≤ x7 ^ (2 : ℕ) → ‖x1 x11 (↑x9 / ↑x7)‖ ≤ ↑(x7 ^ (2 : ℕ)) ^ ((3 / 4 : ℝ) + x2)))
    : (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range x1, ↑(ArithmeticFunction.vonMangoldt x3) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x3 * x2) * Complex.I);
      ∀ (x2 : ℝ), (0 : ℝ) < x2 → ∃ (x4 : ℕ), ∀ (x5 : ℕ), Nat.Prime x5 →
        have x7 : ℕ := x5 ^ (2 : ℕ);
        x4 ≤ x7 ^ (2 : ℕ) → ∀ (x9 : ℤ), x9.natAbs.Coprime x7 →
        ∀ (x11 : ℕ), x7 * x5 < x11 → x11 ≤ x7 ^ (2 : ℕ) → ‖x1 x11 (↑x9 / ↑x7)‖ ≤ ↑(x7 ^ (2 : ℕ)) ^ ((3 / 4 : ℝ) + x2)) := by
  intro x1 x2 hx2
  by_cases h : (1 / 4 : ℝ) < x2
  · exact h₁ x2 h
  · exact h₂ x2 hx2 (le_of_not_gt h)

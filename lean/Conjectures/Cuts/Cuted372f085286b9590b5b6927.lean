import Mathlib

-- child 1 en: Short sums of the von Mangoldt exponential sum at prime-square rational points stay below the modulus-squared scale.
-- child 1 zh: 素数平方有理点处 von Mangoldt 指数和的短区和不超过模数平方尺度。
-- child 2 en: The same bound for lengths between the modulus and its square.
-- child 2 zh: 长度介于模数与模数平方之间时同一条界。

theorem Conjectures.Cuts.Cuted372f085286b9590b5b6927
    (h₁ : (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range x1, ↑(ArithmeticFunction.vonMangoldt x3) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x3 * x2) * Complex.I);
      ∀ (x2 : ℝ), (0 : ℝ) < x2 → ∃ (x4 : ℕ), ∀ (x5 : ℕ), Nat.Prime x5 →
        have x7 : ℕ := x5 ^ (2 : ℕ);
        x4 ≤ x7 ^ (2 : ℕ) → ∀ (x9 : ℤ), x9.natAbs.Coprime x7 →
        ∀ x11, x11 ≤ x7 → ‖x1 x11 (↑x9 / ↑x7)‖ ≤ ↑(x7 ^ (2 : ℕ)) ^ ((3 / 4 : ℝ) + x2)))
    (h₂ : (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range x1, ↑(ArithmeticFunction.vonMangoldt x3) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x3 * x2) * Complex.I);
      ∀ (x2 : ℝ), (0 : ℝ) < x2 → ∃ (x4 : ℕ), ∀ (x5 : ℕ), Nat.Prime x5 →
        have x7 : ℕ := x5 ^ (2 : ℕ);
        x4 ≤ x7 ^ (2 : ℕ) → ∀ (x9 : ℤ), x9.natAbs.Coprime x7 →
        ∀ x11, x7 < x11 → x11 ≤ x7 ^ (2 : ℕ) → ‖x1 x11 (↑x9 / ↑x7)‖ ≤ ↑(x7 ^ (2 : ℕ)) ^ ((3 / 4 : ℝ) + x2)))
    : (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range x1, ↑(ArithmeticFunction.vonMangoldt x3) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x3 * x2) * Complex.I);
      ∀ (x2 : ℝ), (0 : ℝ) < x2 → ∃ (x4 : ℕ), ∀ (x5 : ℕ), Nat.Prime x5 →
        have x7 : ℕ := x5 ^ (2 : ℕ);
        x4 ≤ x7 ^ (2 : ℕ) → ∀ (x9 : ℤ), x9.natAbs.Coprime x7 →
        ∀ x11 ≤ x7 ^ (2 : ℕ), ‖x1 x11 (↑x9 / ↑x7)‖ ≤ ↑(x7 ^ (2 : ℕ)) ^ ((3 / 4 : ℝ) + x2)) := by
  intro x1 x2 hx2
  obtain ⟨N1, h1⟩ := h₁ x2 hx2
  obtain ⟨N2, h2⟩ := h₂ x2 hx2
  refine ⟨max N1 N2, ?_⟩
  intro x5 hp x7 hN x9 hcop x11 hx11
  have hN1 : N1 ≤ x7 ^ 2 := le_trans (le_max_left _ _) hN
  have hN2 : N2 ≤ x7 ^ 2 := le_trans (le_max_right _ _) hN
  by_cases h : x11 ≤ x7
  · exact h1 x5 hp hN1 x9 hcop x11 h
  · exact h2 x5 hp hN2 x9 hcop x11 (by omega) hx11

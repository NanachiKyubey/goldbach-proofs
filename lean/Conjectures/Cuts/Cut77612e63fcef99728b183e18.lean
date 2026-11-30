import Mathlib

-- child 1 en: Middle range: lengths from the modulus up to the modulus times the prime stay below the target scale.
-- child 1 zh: 中段：长度从模数到模数乘素数时不超过目标尺度。
-- child 2 en: Top range: lengths from the modulus times the prime up to the modulus squared.
-- child 2 zh: 顶段：长度从模数乘素数到模数平方。

theorem Conjectures.Cuts.Cut77612e63fcef99728b183e18
    (h₁ : (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range x1, ↑(ArithmeticFunction.vonMangoldt x3) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x3 * x2) * Complex.I);
      ∀ (x2 : ℝ), (0 : ℝ) < x2 → ∃ (x4 : ℕ), ∀ (x5 : ℕ), Nat.Prime x5 →
        have x7 : ℕ := x5 ^ (2 : ℕ);
        x4 ≤ x7 ^ (2 : ℕ) → ∀ (x9 : ℤ), x9.natAbs.Coprime x7 →
        ∀ (x11 : ℕ), x7 < x11 → x11 ≤ x7 * x5 → ‖x1 x11 (↑x9 / ↑x7)‖ ≤ ↑(x7 ^ (2 : ℕ)) ^ ((3 / 4 : ℝ) + x2)))
    (h₂ : (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range x1, ↑(ArithmeticFunction.vonMangoldt x3) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x3 * x2) * Complex.I);
      ∀ (x2 : ℝ), (0 : ℝ) < x2 → ∃ (x4 : ℕ), ∀ (x5 : ℕ), Nat.Prime x5 →
        have x7 : ℕ := x5 ^ (2 : ℕ);
        x4 ≤ x7 ^ (2 : ℕ) → ∀ (x9 : ℤ), x9.natAbs.Coprime x7 →
        ∀ (x11 : ℕ), x7 * x5 < x11 → x11 ≤ x7 ^ (2 : ℕ) → ‖x1 x11 (↑x9 / ↑x7)‖ ≤ ↑(x7 ^ (2 : ℕ)) ^ ((3 / 4 : ℝ) + x2)))
    : (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range x1, ↑(ArithmeticFunction.vonMangoldt x3) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x3 * x2) * Complex.I);
      ∀ (x2 : ℝ), (0 : ℝ) < x2 → ∃ (x4 : ℕ), ∀ (x5 : ℕ), Nat.Prime x5 →
        have x7 : ℕ := x5 ^ (2 : ℕ);
        x4 ≤ x7 ^ (2 : ℕ) → ∀ (x9 : ℤ), x9.natAbs.Coprime x7 →
        ∀ (x11 : ℕ), x7 < x11 → x11 ≤ x7 ^ (2 : ℕ) → ‖x1 x11 (↑x9 / ↑x7)‖ ≤ ↑(x7 ^ (2 : ℕ)) ^ ((3 / 4 : ℝ) + x2)) := by
  intro x1 x2 hx2
  obtain ⟨N1, h1⟩ := h₁ x2 hx2
  obtain ⟨N2, h2⟩ := h₂ x2 hx2
  refine ⟨max N1 N2, ?_⟩
  intro x5 hp x7 hN x9 hcop x11 hgt hle
  have hN1 : N1 ≤ x7 ^ 2 := le_trans (le_max_left _ _) hN
  have hN2 : N2 ≤ x7 ^ 2 := le_trans (le_max_right _ _) hN
  by_cases h : x11 ≤ x7 * x5
  · exact h1 x5 hp hN1 x9 hcop x11 hgt h
  · exact h2 x5 hp hN2 x9 hcop x11 (not_le.mp h) hle

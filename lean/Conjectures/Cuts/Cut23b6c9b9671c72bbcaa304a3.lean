import Mathlib

-- child 1 zh: 上半支绝对值估计：加权 PNT-AP 误差减去主项后不超过 x3/(840 log x3)。
-- child 1 en: Upper half of the absolute value bound: the weighted prime-counting error minus the main term stays below x3/(840 log x3).
-- child 2 zh: 下半支绝对值估计：减去主项后的误差不小于 -x3/(840 log x3)。
-- child 2 en: Lower half of the absolute value bound: the error minus the main term stays above -x3/(840 log x3).

theorem Conjectures.Cuts.Cut23b6c9b9671c72bbcaa304a3
    (h₁ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → ∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3))
    (h₂ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → -(↑x3 / ((840 : ℝ) * Real.log ↑x3)) ≤ ∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) := by
  intro x1 x2 x3 h3 h10 hlt hcop h8
  have hA := h₁ x1 x2 x3 h3 h10 hlt hcop h8
  have hB := h₂ x1 x2 x3 h3 h10 hlt hcop h8
  rw [abs_le]
  exact ⟨by linarith only [hB], by linarith only [hA]⟩

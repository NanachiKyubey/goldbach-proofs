import Mathlib

-- child 1 zh: 上半侧，AP 的 psi 误差减去主项后不超过 x 除以 10080 log x。
-- child 2 zh: 下半侧，主项减去 AP 的 psi 误差后不超过 x 除以 10080 log x。

theorem Conjectures.Cuts.Cut6a76db498d921acc1c945c73
    (h₁ : ∀ (x1 x2 x3 : ℕ), (31 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → (∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - (∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9.Coprime x1, ArithmeticFunction.vonMangoldt x9) / ↑x1.totient) ≤ ↑x3 / ((10080 : ℝ) * Real.log ↑x3))
    (h₂ : ∀ (x1 x2 x3 : ℕ), (31 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → (-(∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - (∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9.Coprime x1, ArithmeticFunction.vonMangoldt x9) / ↑x1.totient)) ≤ ↑x3 / ((10080 : ℝ) * Real.log ↑x3)) :
    (∀ (x1 x2 x3 : ℕ), (31 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - (∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9.Coprime x1, ArithmeticFunction.vonMangoldt x9) / ↑x1.totient| ≤ ↑x3 / ((10080 : ℝ) * Real.log ↑x3)) := by
  intro x1 x2 x3 h1 h2 h3 h4 h5
  have hA := h₁ x1 x2 x3 h1 h2 h3 h4 h5
  have hC := h₂ x1 x2 x3 h1 h2 h3 h4 h5
  exact abs_le.mpr ⟨by linarith, hA⟩

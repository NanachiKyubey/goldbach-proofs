import Mathlib

-- child 1 zh: 模数 11 到 15 的同一显式误差界。
-- child 2 zh: 模数 15 到 20 的同一显式误差界。

theorem Conjectures.Cuts.Cutc2fd9a4602b6c632bd668c43
    (h₁ : ∀ (x1 x2 x3 : ℕ), (11 : ℕ) ≤ x1 → x1 ≤ (20 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x1 ≤ (15 : ℕ) → |∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3))
    (h₂ : ∀ (x1 x2 x3 : ℕ), (11 : ℕ) ≤ x1 → x1 ≤ (20 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → (15 : ℕ) ≤ x1 → |∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) :
    (∀ (x1 x2 x3 : ℕ), (11 : ℕ) ≤ x1 → x1 ≤ (20 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) := by
  intro x1 x2 x3 h1 h2 h3 h4 h5
  by_cases h : x1 ≤ (15 : ℕ)
  · exact h₁ x1 x2 x3 h1 h2 h3 h4 h5 h
  · have hge : (15 : ℕ) ≤ x1 := by
      by_contra hc
      push_neg at hc
      exact h hc.le
    exact h₂ x1 x2 x3 h1 h2 h3 h4 h5 hge

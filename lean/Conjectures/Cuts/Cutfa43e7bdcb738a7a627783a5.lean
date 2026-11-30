import Mathlib

-- child 1 zh: 低半区间 8·10^9 ≤ x3 ≤ 9·10^9 上奇模数的 von Mangoldt 进展误差界。
-- child 1 en: Lower half 8000000000 <= x3 <= 9000000000 of the odd-modulus von Mangoldt progression error bound.
-- child 2 zh: 高半区间 9·10^9 < x3 ≤ 10^10 上的同一误差界。
-- child 2 en: Upper half 9000000000 < x3 <= 10^10 of the same error bound.

theorem Conjectures.Cuts.Cutfa43e7bdcb738a7a627783a5
    (h₁ : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Odd x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (10 : ℕ) → x3 ≤ (9000000000 : ℕ) → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3))
    (h₂ : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Odd x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (10 : ℕ) → (9000000000 : ℕ) < x3 → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3)) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Odd x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (10 : ℕ) → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3) := by
  intro x1 x2 x3 h1 h2 h3 h4 h5 h6 h7
  by_cases h : x3 ≤ 9000000000
  · exact h₁ x1 x2 x3 h1 h2 h3 h4 h5 h6 h7 h
  · exact h₂ x1 x2 x3 h1 h2 h3 h4 h5 h6 h7 (lt_of_not_ge h)

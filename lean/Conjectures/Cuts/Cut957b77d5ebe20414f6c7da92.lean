import Mathlib

-- child 1 zh: 有界段 8·10^9 ≤ x3 ≤ 10^10 上的模 6 层误差界。
-- child 1 en: The modulus-6 layer error bound on the bounded range 8e9 <= x3 <= 1e10.
-- child 2 zh: 尾部 x3 > 10^10 上的同一误差界。
-- child 2 en: The same error bound on the tail x3 > 1e10.

theorem Conjectures.Cuts.Cut957b77d5ebe20414f6c7da92
    (h1 : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → Even x1 → x1 ≤ (10 : ℕ) → x1 ≤ (6 : ℕ) → (4 : ℕ) < x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (10 : ℕ) → |∑ x14 ∈ Finset.range (x3 + (1 : ℕ)) with x14 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x14 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3))
    (h2 : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → Even x1 → x1 ≤ (10 : ℕ) → x1 ≤ (6 : ℕ) → (4 : ℕ) < x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (10 : ℕ) < x3 → |∑ x14 ∈ Finset.range (x3 + (1 : ℕ)) with x14 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x14 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → Even x1 → x1 ≤ (10 : ℕ) → x1 ≤ (6 : ℕ) → (4 : ℕ) < x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x14 ∈ Finset.range (x3 + (1 : ℕ)) with x14 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x14 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) := by
  intro x1 x2 x3 h3 h105 h30 hEven h10 h6 h4lt hlt hcop h8
  by_cases hcut : x3 ≤ (10 : ℕ) ^ (10 : ℕ)
  · exact h1 x1 x2 x3 h3 h105 h30 hEven h10 h6 h4lt hlt hcop h8 hcut
  · exact h2 x1 x2 x3 h3 h105 h30 hEven h10 h6 h4lt hlt hcop (lt_of_not_ge hcut)

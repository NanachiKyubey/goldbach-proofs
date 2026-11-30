import Mathlib

-- child 1 zh: 低半 9·10^9 ≤ x3 ≤ 9.5·10^9 上的等差数列 von Mangoldt 误差界。
-- child 1 en: The progression von Mangoldt error bound on the lower half 9e9 <= x3 <= 9.5e9.
-- child 2 zh: 高半 9.5·10^9 < x3 ≤ 10^10 上的同一误差界。
-- child 2 en: The same error bound on the upper half 9.5e9 < x3 <= 1e10.

theorem Conjectures.Cuts.Cut29c2c018c1c612e0d2efdd2e
    (h1 : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Odd x1 → x2 < x1 → x2.Coprime x1 → (9000000000 : ℕ) ≤ x3 → x3 ≤ (9500000000 : ℕ) → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3)
    (h2 : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Odd x1 → x2 < x1 → x2.Coprime x1 → (9500000000 : ℕ) < x3 → x3 ≤ (10 : ℕ) ^ (10 : ℕ) → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Odd x1 → x2 < x1 → x2.Coprime x1 → (9000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (10 : ℕ) → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3) := by
  intro x1 x2 x3 h3 h105 hodd hlt hcop h9 h10
  by_cases hcut : x3 ≤ (9500000000 : ℕ)
  · exact h1 x1 x2 x3 h3 h105 hodd hlt hcop h9 hcut
  · exact h2 x1 x2 x3 h3 h105 hodd hlt hcop (lt_of_not_ge hcut) h10

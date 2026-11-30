import Mathlib

-- child 1 zh: 低半 8·10^9 ≤ x3 ≤ 8.5·10^9 上的等差数列 von Mangoldt 误差界。
-- child 1 en: The progression von Mangoldt error bound on the lower half 8e9 <= x3 <= 8.5e9.
-- child 2 zh: 高半 8.5·10^9 < x3 ≤ 9·10^9 上的同一误差界。
-- child 2 en: The same error bound on the upper half 8.5e9 < x3 <= 9e9.

theorem Conjectures.Cuts.Cute9d0cc55c88d1f89096a4c71
    (h1 : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Odd x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (8500000000 : ℕ) → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3)
    (h2 : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Odd x1 → x2 < x1 → x2.Coprime x1 → (8500000000 : ℕ) < x3 → x3 ≤ (9000000000 : ℕ) → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Odd x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (9000000000 : ℕ) → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3) := by
  intro x1 x2 x3 h3 h105 hodd hlt hcop h8 h9
  by_cases hcut : x3 ≤ (8500000000 : ℕ)
  · exact h1 x1 x2 x3 h3 h105 hodd hlt hcop h8 hcut
  · exact h2 x1 x2 x3 h3 h105 hodd hlt hcop (lt_of_not_ge hcut) h9

import Mathlib

-- child 1 zh: 等差数列 von Mangoldt 误差在 8·10^9 ≤ x3 ≤ 9·10^9 段上不超过 4√x3 + log x3。
-- child 1 en: The progression von Mangoldt error is at most 4 sqrt(x3) + log x3 on 8e9 ≤ x3 ≤ 9e9.
-- child 2 zh: 同一误差界在 9·10^9 ≤ x3 ≤ 10^10 段上成立。
-- child 2 en: The same bound holds on 9e9 ≤ x3 ≤ 1e10.
theorem Conjectures.Cuts.Cut8265219e04d77416e4f1075a
    (h1 : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Odd x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (9000000000 : ℕ) → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3)
    (h2 : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Odd x1 → x2 < x1 → x2.Coprime x1 → (9000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (10 : ℕ) → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3) :
    ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Odd x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (10 : ℕ) → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3 := by
  intro x1 x2 x3 hq1 hq2 hodd ha hcop h8 h10
  by_cases h : x3 ≤ (9000000000 : ℕ)
  · exact h1 x1 x2 x3 hq1 hq2 hodd ha hcop h8 h
  · exact h2 x1 x2 x3 hq1 hq2 hodd ha hcop (le_of_lt (lt_of_not_ge h)) h10

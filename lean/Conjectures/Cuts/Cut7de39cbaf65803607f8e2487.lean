import Mathlib

-- child 1 zh: 模数至多三时，显式 von Mangoldt 误差界成立。
-- child 1 en: For moduli at most three the explicit von Mangoldt error bound holds.
-- child 2 zh: 模数为四或五时同一边界成立。
-- child 2 en: For moduli four and five the same bound holds.

theorem Conjectures.Cuts.Cut7de39cbaf65803607f8e2487
    (h0 : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) → x1 ≤ (5 : ℕ) → (x1 ≤ 3) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3))
    (h2 : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) → x1 ≤ (5 : ℕ) → (3 < x1) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) → x1 ≤ (5 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) := by
  intro x1 x2 x3 h3 h10 h5 hlt hcop h8
  by_cases h : x1 ≤ 3
  · exact h0 x1 x2 x3 h3 h10 h5 h hlt hcop h8
  · exact h2 x1 x2 x3 h3 h10 h5 (lt_of_not_ge h) hlt hcop h8

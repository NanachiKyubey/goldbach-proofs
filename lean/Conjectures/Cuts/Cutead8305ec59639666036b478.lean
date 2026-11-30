import Mathlib

-- child 1 zh: 模数不超过五时，显式算术级数 von Mangoldt 误差界成立。
-- child 1 en: For moduli at most five the explicit von Mangoldt error bound in progressions holds.
-- child 2 zh: 模数在六到十之间时同一边界成立。
-- child 2 en: For moduli between six and ten the same bound holds.

theorem Conjectures.Cuts.Cutead8305ec59639666036b478
    (h0 : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) → (x1 ≤ 5) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3))
    (h2 : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) → (5 < x1) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) := by
  intro x1 x2 x3 h3 h10 hlt hcop h8
  by_cases h : x1 ≤ 5
  · exact h0 x1 x2 x3 h3 h10 h hlt hcop h8
  · exact h2 x1 x2 x3 h3 h10 (lt_of_not_ge h) hlt hcop h8

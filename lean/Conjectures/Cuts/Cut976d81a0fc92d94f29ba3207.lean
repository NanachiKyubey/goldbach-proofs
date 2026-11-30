import Mathlib

-- Halving the range of the explicit BMOR von Mangoldt estimate for small moduli: the tail
-- 8*10^9 <= x3 is split at 10^12. Both pieces keep the parent hypotheses and conclusion, so
-- the parent follows by one case split on x3.
-- Source: frozen statement of L-goldbach-cut-15e4e6eb57fe3e2ae70f23a0.
-- child 1 zh: 8*10^9 <= x3 <= 10^12 上的显式 BMOR von Mangoldt 上界。
-- child 1 en: Explicit BMOR von Mangoldt upper bound for 8*10^9 <= x3 <= 10^12.
-- child 2 zh: x3 >= 10^12 上的显式 BMOR von Mangoldt 上界。
-- child 2 en: Explicit BMOR von Mangoldt upper bound for x3 >= 10^12.

theorem Conjectures.Cuts.Cut976d81a0fc92d94f29ba3207
    (h₁ : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → ∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)))
    (h₂ : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → x2 < x1 → x2.Coprime x1 → (1000000000000 : ℕ) ≤ x3 → ∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3))) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → ∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) := by
  intro x1 x2 x3 a b c d e f
  by_cases h : x3 ≤ (10 : ℕ) ^ (12 : ℕ)
  · exact h₁ x1 x2 x3 a b c d e f h
  · exact h₂ x1 x2 x3 a b c d e (le_of_lt (not_le.mp h))

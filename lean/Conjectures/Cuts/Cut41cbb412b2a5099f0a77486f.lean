import Mathlib

-- Halving the range of the explicit BMOR von Mangoldt lower estimate for small moduli: the tail
-- 8*10^9 <= x3 is split at 10^12. Both pieces keep the parent hypotheses and conclusion.
-- Source: frozen statement of L-goldbach-cut-9713908c04b90cc6f650479d.
-- child 1 zh: 8*10^9 <= x3 <= 10^12 上的显式 BMOR von Mangoldt 下界。
-- child 1 en: Explicit BMOR von Mangoldt lower bound for 8*10^9 <= x3 <= 10^12.
-- child 2 zh: x3 >= 10^12 上的显式 BMOR von Mangoldt 下界。
-- child 2 en: Explicit BMOR von Mangoldt lower bound for x3 >= 10^12.

theorem Conjectures.Cuts.Cut41cbb412b2a5099f0a77486f
    (h₁ : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → -(↑x3 / ((840 : ℝ) * Real.log ↑x3)) ≤ ∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient))
    (h₂ : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → x2 < x1 → x2.Coprime x1 → (1000000000000 : ℕ) ≤ x3 → -(↑x3 / ((840 : ℝ) * Real.log ↑x3)) ≤ ∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient)) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → -(↑x3 / ((840 : ℝ) * Real.log ↑x3)) ≤ ∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient) := by
  intro x1 x2 x3 a b c d e f
  by_cases h : x3 ≤ (10 : ℕ) ^ (12 : ℕ)
  · exact h₁ x1 x2 x3 a b c d e f h
  · exact h₂ x1 x2 x3 a b c d e (le_of_lt (not_le.mp h))

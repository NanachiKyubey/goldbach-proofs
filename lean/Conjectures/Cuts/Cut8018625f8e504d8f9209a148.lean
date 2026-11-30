import Mathlib

-- Range-halving cut at 10^0: the frozen statement of L-goldbach-cut-601166c75b136066768c6290 is split into two independent
-- closed sub-claims covering the two pieces of the range, with every other hypothesis and
-- the explicit right-hand side untouched. The parent follows by one case split.
-- Source: frozen statement of L-goldbach-cut-601166c75b136066768c6290 (moduli 3..15, explicit von Mangoldt one-sided bound).
-- child 1 en: lower piece of the range, same conclusion as the parent.
-- child 2 en: upper piece of the range, same conclusion as the parent.

theorem Conjectures.Cuts.Cut8018625f8e504d8f9209a148
    (h₁ : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (15 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → (x3) ≤ (1000000000000 : ℕ) → ∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)))
    (h₂ : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (15 : ℕ) → x2 < x1 → x2.Coprime x1 → (1000000000000 : ℕ) ≤ x3 → ∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3))) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (15 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → ∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) := by
  intro x1 x2 x3 a0 a1 a2 a3 a4 a5
  by_cases h : x3 ≤ (1000000000000 : ℕ)
  · exact h₁ x1 x2 x3 a0 a1 a2 a3 a4 a5 h
  · exact h₂ x1 x2 x3 a0 a1 a2 a3 a4 (le_of_lt (not_le.mp h))

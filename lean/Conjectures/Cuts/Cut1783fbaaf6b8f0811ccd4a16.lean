import Mathlib

-- Range-halving cut at 10^0: the frozen statement of L-goldbach-cut-c1e9ee5bea81cca90ce3166c is split into two independent
-- closed sub-claims covering the two pieces of the range, with every other hypothesis and
-- the explicit right-hand side untouched. The parent follows by one case split.
-- Source: frozen statement of L-goldbach-cut-c1e9ee5bea81cca90ce3166c (2-adic layer 4 | q, 8*10^9 <= x3 <= 10^10).
-- child 1 en: lower piece of the range, same conclusion as the parent.
-- child 2 en: upper piece of the range, same conclusion as the parent.

theorem Conjectures.Cuts.Cut1783fbaaf6b8f0811ccd4a16
    (h₁ : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Even x1 → (4 : ℕ) ∣ x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → (x3) ≤ (9000000000 : ℕ) → |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3))
    (h₂ : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Even x1 → (4 : ℕ) ∣ x1 → x2 < x1 → x2.Coprime x1 → (9000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (10 : ℕ) → |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3)) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Even x1 → (4 : ℕ) ∣ x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (10 : ℕ) → |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3) := by
  intro x1 x2 x3 a0 a1 a2 a3 a4 a5 a6 a7
  by_cases h : x3 ≤ (9000000000 : ℕ)
  · exact h₁ x1 x2 x3 a0 a1 a2 a3 a4 a5 a6 h
  · exact h₂ x1 x2 x3 a0 a1 a2 a3 a4 a5 (le_of_lt (not_le.mp h)) a7

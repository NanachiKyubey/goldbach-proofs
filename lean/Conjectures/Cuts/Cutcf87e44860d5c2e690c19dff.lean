import Mathlib

-- Halving the bounded range 10^10 <= x3 <= 10^12 of the explicit von Mangoldt estimate on the
-- q = 2 mod 4 layer at 10^11. Both halves keep every other hypothesis and the same explicit
-- right-hand side, so the parent follows by one case split on x3.
-- Source: frozen statement of L-goldbach-cut-28c28816cc444572ff8b878e.
-- child 1 zh: 层 q = 2 mod 4 上 10^10 <= x3 <= 10^11 的显式 von Mangoldt 估计。
-- child 1 en: Explicit von Mangoldt estimate on the q = 2 mod 4 layer for 10^10 <= x3 <= 10^11.
-- child 2 zh: 层 q = 2 mod 4 上 10^11 <= x3 <= 10^12 的显式 von Mangoldt 估计。
-- child 2 en: Explicit von Mangoldt estimate on the q = 2 mod 4 layer for 10^11 <= x3 <= 10^12.

theorem Conjectures.Cuts.Cutcf87e44860d5c2e690c19dff
    (h₁ : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Even x1 → ¬(4 : ℕ) ∣ x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (10 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (11 : ℕ) → |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3))
    (h₂ : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Even x1 → ¬(4 : ℕ) ∣ x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (11 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3)) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Even x1 → ¬(4 : ℕ) ∣ x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (10 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3) := by
  intro x1 x2 x3 a b c d e f g k
  by_cases h : x3 ≤ (10 : ℕ) ^ (11 : ℕ)
  · exact h₁ x1 x2 x3 a b c d e f g h
  · exact h₂ x1 x2 x3 a b c d e f (le_of_lt (not_le.mp h)) k

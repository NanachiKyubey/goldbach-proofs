import Mathlib

-- child 1 zh: 小剩余类情形，即 x2 * x2 < x1 时的偏差估计
-- child 1 en: small residue class, when x2 * x2 < x1
-- child 2 zh: 大剩余类情形，即 x1 ≤ x2 * x2 时的偏差估计
-- child 2 en: large residue class, when x1 <= x2 * x2
theorem Conjectures.Cuts.Cute7e884f1e4ddc431d29634a3 (h₁ : ∀ (x1 x2 x3 : ℕ), (31 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x2 * x2 < x1 → |∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) (h₂ : ∀ (x1 x2 x3 : ℕ), (31 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x1 ≤ x2 * x2 → |∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) : ∀ (x1 x2 x3 : ℕ), (31 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3) := by
  intro x1 x2 x3 hp1 hp2 hp3 hp4 hp5
  by_cases hc : x2 * x2 < x1
  · exact h₁ x1 x2 x3 hp1 hp2 hp3 hp4 hp5 hc
  · exact h₂ x1 x2 x3 hp1 hp2 hp3 hp4 hp5 (Nat.le_of_not_lt hc)

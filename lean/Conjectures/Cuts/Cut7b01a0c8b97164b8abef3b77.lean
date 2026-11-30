import Mathlib

-- Split by the size of the residue class: small residues versus large residues.
-- child 1 zh: 小剩余类情形，即 2 * x2 < x1 时的偏差估计。
-- child 1 en: Small residue case, the estimate when 2 * x2 < x1 holds.
-- child 2 zh: 大剩余类情形，即 x1 ≤ 2 * x2 时的偏差估计。
-- child 2 en: Large residue case, the estimate when x1 <= 2 * x2 holds.

theorem Conjectures.Cuts.Cut7b01a0c8b97164b8abef3b77 (h₁ : ∀ (x1 x2 x3 : ℕ), (11 : ℕ) ≤ x1 → x1 ≤ (30 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → 2 * x2 < x1 → |∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) (h₂ : ∀ (x1 x2 x3 : ℕ), (11 : ℕ) ≤ x1 → x1 ≤ (30 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x1 ≤ 2 * x2 → |∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) : ∀ (x1 x2 x3 : ℕ), (11 : ℕ) ≤ x1 → x1 ≤ (30 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3) := by
  intro x1 x2 x3 hp1 hp2 hp3 hp4 hp5
  by_cases hc : 2 * x2 < x1
  · exact h₁ x1 x2 x3 hp1 hp2 hp3 hp4 hp5 hc
  · exact h₂ x1 x2 x3 hp1 hp2 hp3 hp4 hp5 (Nat.le_of_not_lt hc)

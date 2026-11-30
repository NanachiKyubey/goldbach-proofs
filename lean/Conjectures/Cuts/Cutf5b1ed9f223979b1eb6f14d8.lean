import Mathlib

-- Split the absolute-value estimate into its two one-sided bounds.
-- child 1 zh: 保留上界一侧，即变异项不超过 (x3 / (840 log x3))。
-- child 1 en: Keep only the upper half of the absolute value: the discrepancy is at most x3 / (840 log x3).
-- child 2 zh: 保留下界一侧，即变异项不小于 -(x3 / (840 log x3))。
-- child 2 en: Keep only the lower half of the absolute value: the discrepancy is at least -x3 / (840 log x3).

theorem Conjectures.Cuts.Cutf5b1ed9f223979b1eb6f14d8 (h₁ : ∀ (x1 x2 x3 : ℕ), (11 : ℕ) ≤ x1 → x1 ≤ (30 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → ∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) (h₂ : ∀ (x1 x2 x3 : ℕ), (11 : ℕ) ≤ x1 → x1 ≤ (30 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → -(↑x3 / ((840 : ℝ) * Real.log ↑x3)) ≤ ∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient) : ∀ (x1 x2 x3 : ℕ), (11 : ℕ) ≤ x1 → x1 ≤ (30 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3) := by
  intro x1 x2 x3 hp1 hp2 hp3 hp4 hp5
  exact abs_le.mpr ⟨h₂ x1 x2 x3 hp1 hp2 hp3 hp4 hp5, h₁ x1 x2 x3 hp1 hp2 hp3 hp4 hp5⟩

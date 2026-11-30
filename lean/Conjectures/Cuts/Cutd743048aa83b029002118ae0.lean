import Mathlib

theorem Conjectures.Cuts.Cutd743048aa83b029002118ae0
    (h1 : ∀ (x1 : ℝ), (0 : ℝ) < x1 → x1 ≤ (1 : ℝ) → ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∃ (x5 : ℕ), ∀ x6 ≥ x5, ↑{x8 : ℕ | x8 ∈ Finset.Ioc x6 ((2 : ℕ) * x6) ∧ Even x8 ∧ ∑ x9 ∈ Finset.range (x8 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x9 * ArithmeticFunction.vonMangoldt (x8 - x9) ≤ x1 * √↑x8 * Real.log ↑x8}.ncard ≤ x3 * √↑x6)
    (h2 : ∀ (x1 : ℝ), (1 : ℝ) < x1 → ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∃ (x5 : ℕ), ∀ x6 ≥ x5, ↑{x8 : ℕ | x8 ∈ Finset.Ioc x6 ((2 : ℕ) * x6) ∧ Even x8 ∧ ∑ x9 ∈ Finset.range (x8 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x9 * ArithmeticFunction.vonMangoldt (x8 - x9) ≤ x1 * √↑x8 * Real.log ↑x8}.ncard ≤ x3 * √↑x6) :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∃ (x5 : ℕ), ∀ x6 ≥ x5, ↑{x8 : ℕ | x8 ∈ Finset.Ioc x6 ((2 : ℕ) * x6) ∧ Even x8 ∧ ∑ x9 ∈ Finset.range (x8 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x9 * ArithmeticFunction.vonMangoldt (x8 - x9) ≤ x1 * √↑x8 * Real.log ↑x8}.ncard ≤ x3 * √↑x6 := by
  intro x1 hx1
  by_cases hx : x1 ≤ (1 : ℝ)
  · exact h1 x1 hx1 hx
  · exact h2 x1 (lt_of_not_ge hx)

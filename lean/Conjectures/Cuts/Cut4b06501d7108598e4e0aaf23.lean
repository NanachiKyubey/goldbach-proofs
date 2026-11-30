import Mathlib

/-! Cut of `L-goldbach-cut-c7e4f3fa4fea0ff659ed2a10` into initial segment (n <= 10^12) and tail (n > 10^12). -/

theorem Conjectures.Cuts.Cut4b06501d7108598e4e0aaf23
    (h1 : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ x4 ≥ x3, x4 ≤ (10 : ℕ) ^ (12 : ℕ) → (2 : ℕ) ≤ x4 → ∀ (x7 : ℚ), ∀ x8 ≤ x4, ‖∑ x10 ∈ Finset.range x8, ↑(ArithmeticFunction.vonMangoldt x10) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x10 * ↑x7) * Complex.I)‖ ≤ ↑x4 ^ x1 * (↑x4 / √↑x7.den + √(↑x4 * ↑x7.den)))
    (h2 : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ x4 ≥ x3, (10 : ℕ) ^ (12 : ℕ) < x4 → (2 : ℕ) ≤ x4 → ∀ (x7 : ℚ), ∀ x8 ≤ x4, ‖∑ x10 ∈ Finset.range x8, ↑(ArithmeticFunction.vonMangoldt x10) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x10 * ↑x7) * Complex.I)‖ ≤ ↑x4 ^ x1 * (↑x4 / √↑x7.den + √(↑x4 * ↑x7.den))) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ x4 ≥ x3, (2 : ℕ) ≤ x4 → ∀ (x7 : ℚ), ∀ x8 ≤ x4, ‖∑ x10 ∈ Finset.range x8, ↑(ArithmeticFunction.vonMangoldt x10) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x10 * ↑x7) * Complex.I)‖ ≤ ↑x4 ^ x1 * (↑x4 / √↑x7.den + √(↑x4 * ↑x7.den))) := by
  try dsimp only [] at h1 h2 ⊢
  intro x1 hy0
  obtain ⟨N1, H1⟩ := h1 x1 hy0
  obtain ⟨N2, H2⟩ := h2 x1 hy0
  refine ⟨max N1 N2, ?_⟩
  intro n hn
  by_cases h : n ≤ (10 : ℕ) ^ (12 : ℕ)
  · exact H1 n (le_trans (le_max_left _ _) hn) h
  · exact H2 n (le_trans (le_max_right _ _) hn) (lt_of_not_ge h)

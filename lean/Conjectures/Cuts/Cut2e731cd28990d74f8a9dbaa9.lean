import Mathlib

-- child 1 en: For all rational frequencies and summation lengths, prove the full exact-center rate whenever the classical Vaughan term Y^(4/5) is at most N/sqrt(d)+sqrt(N*d), where d is the reduced denominator.
-- child 1 zh: 对所有有理频率与前缀长度，证明在 Y 的五分之四次幂不超过两项分母界之和时的完整精确中心估计。
-- child 2 en: Prove the exact-center estimate in the complementary range of long sums where Y^(4/5) exceeds N/sqrt(d)+sqrt(N*d).
-- child 2 zh: 对 Y 的五分之四次幂超过两项分母界之和的长前缀证明精确中心估计。

theorem Conjectures.Cuts.Cut2e731cd28990d74f8a9dbaa9
    (absorbed : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ x4 ≥ x3, (2 : ℕ) ≤ x4 → ∀ (x7 : ℚ), ∀ x8 ≤ x4, (↑x8 : ℝ)^(4/5 : ℝ) ≤ ↑x4 / √↑x7.den + √(↑x4 * ↑x7.den) → ‖∑ x10 ∈ Finset.range x8, ↑(ArithmeticFunction.vonMangoldt x10) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x10 * ↑x7) * Complex.I)‖ ≤ ↑x4 ^ x1 * (↑x4 / √↑x7.den + √(↑x4 * ↑x7.den)))
    (longRange : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ x4 ≥ x3, (2 : ℕ) ≤ x4 → ∀ (x7 : ℚ), ∀ x8 ≤ x4, (↑x4 / √↑x7.den + √(↑x4 * ↑x7.den)) < (↑x8 : ℝ)^(4/5 : ℝ) → ‖∑ x10 ∈ Finset.range x8, ↑(ArithmeticFunction.vonMangoldt x10) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x10 * ↑x7) * Complex.I)‖ ≤ ↑x4 ^ x1 * (↑x4 / √↑x7.den + √(↑x4 * ↑x7.den))) : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ x4 ≥ x3, (2 : ℕ) ≤ x4 → ∀ (x7 : ℚ), ∀ x8 ≤ x4, ‖∑ x10 ∈ Finset.range x8, ↑(ArithmeticFunction.vonMangoldt x10) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x10 * ↑x7) * Complex.I)‖ ≤ ↑x4 ^ x1 * (↑x4 / √↑x7.den + √(↑x4 * ↑x7.den)) := by
  intro η hη
  obtain ⟨U,hU⟩ := absorbed η hη
  obtain ⟨V,hV⟩ := longRange η hη
  refine ⟨max U V,?_⟩
  intro N hn hN θ Y hY
  by_cases h : (Y:ℝ)^(4/5:ℝ) ≤ (N:ℝ)/Real.sqrt θ.den + Real.sqrt ((N:ℝ)*θ.den)
  · exact hU N ((le_max_left U V).trans hn) hN θ Y hY h
  · exact hV N ((le_max_right U V).trans hn) hN θ Y hY (lt_of_not_ge h)

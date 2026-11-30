import Mathlib

-- child 1 zh: 小范围左半 73.2 ≤ x ≤ 10^3 上的加权 von Mangoldt 特征和界。
-- child 1 en: The weighted von Mangoldt character-sum bound on the left half 73.2 <= x <= 10^3.
-- child 2 zh: 小范围右半 10^3 < x ≤ 10^6 上的同一界。
-- child 2 en: The same bound on the right half 10^3 < x <= 10^6.

theorem Conjectures.Cuts.Cut006eb0b4d8b59d61d4a28fa2
    (h1 : ∀ (x1 : ℝ) (x2 : ℕ) [x3 : NeZero x2] (x4 : DirichletCharacter ℂ x2), 73.2 ≤ x1 → x1 ≤ (10 : ℝ) ^ (3 : ℕ) → (3 : ℕ) ≤ x2 → x4 ≠ (1 : DirichletCharacter ℂ x2) → ‖∑ x9 ∈ Finset.Icc (1 : ℕ) ⌊x1⌋₊, ↑(ArithmeticFunction.vonMangoldt x9) * x4 ↑x9‖ ≤ √x1 * (Real.log x1 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x2 * Real.log x1 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x1 + (1 / 2 : ℝ) * Real.log ↑x2))
    (h2 : ∀ (x1 : ℝ) (x2 : ℕ) [x3 : NeZero x2] (x4 : DirichletCharacter ℂ x2), (10 : ℝ) ^ (3 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (6 : ℕ) → (3 : ℕ) ≤ x2 → x4 ≠ (1 : DirichletCharacter ℂ x2) → ‖∑ x9 ∈ Finset.Icc (1 : ℕ) ⌊x1⌋₊, ↑(ArithmeticFunction.vonMangoldt x9) * x4 ↑x9‖ ≤ √x1 * (Real.log x1 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x2 * Real.log x1 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x1 + (1 / 2 : ℝ) * Real.log ↑x2)) :
    (∀ (x1 : ℝ) (x2 : ℕ) [x3 : NeZero x2] (x4 : DirichletCharacter ℂ x2), 73.2 ≤ x1 → x1 ≤ (10 : ℝ) ^ (6 : ℕ) → (3 : ℕ) ≤ x2 → x4 ≠ (1 : DirichletCharacter ℂ x2) → ‖∑ x9 ∈ Finset.Icc (1 : ℕ) ⌊x1⌋₊, ↑(ArithmeticFunction.vonMangoldt x9) * x4 ↑x9‖ ≤ √x1 * (Real.log x1 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x2 * Real.log x1 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x1 + (1 / 2 : ℝ) * Real.log ↑x2)) := by
  intro x1 x2 hx2 x4 h73 h6 h3 hne
  by_cases hcut : x1 ≤ (10 : ℝ) ^ (3 : ℕ)
  · exact h1 x1 x2 x4 h73 hcut h3 hne
  · exact h2 x1 x2 x4 (lt_of_not_ge hcut) h6 h3 hne

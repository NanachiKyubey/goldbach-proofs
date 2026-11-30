import Mathlib

-- child 1 zh: 有界段 10^6 ≤ x ≤ 10^12 上的同一显式界。
-- child 1 en: The same explicit bound on the bounded range 10^6 <= x <= 10^12.
-- child 2 zh: 尾部 10^12 < x 上的同一显式界。
-- child 2 en: The same explicit bound on the tail 10^12 < x.

theorem Conjectures.Cuts.Cuta6e51c4d273e3c393bcc34c0
    (h1 : ∀ (x1 : ℝ) (x2 : ℕ) [x3 : NeZero x2] (x4 : DirichletCharacter ℂ x2), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) → (3 : ℕ) ≤ x2 → x4 ≠ (1 : DirichletCharacter ℂ x2) → ‖∑ x8 ∈ Finset.Icc (1 : ℕ) ⌊x1⌋₊, ↑(ArithmeticFunction.vonMangoldt x8) * x4 ↑x8‖ ≤ √x1 * (Real.log x1 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x2 * Real.log x1 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x1 + (1 / 2 : ℝ) * Real.log ↑x2))
    (h2 : ∀ (x1 : ℝ) (x2 : ℕ) [x3 : NeZero x2] (x4 : DirichletCharacter ℂ x2), (10 : ℝ) ^ (12 : ℕ) < x1 → (3 : ℕ) ≤ x2 → x4 ≠ (1 : DirichletCharacter ℂ x2) → ‖∑ x8 ∈ Finset.Icc (1 : ℕ) ⌊x1⌋₊, ↑(ArithmeticFunction.vonMangoldt x8) * x4 ↑x8‖ ≤ √x1 * (Real.log x1 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x2 * Real.log x1 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x1 + (1 / 2 : ℝ) * Real.log ↑x2)) :
    (∀ (x1 : ℝ) (x2 : ℕ) [x3 : NeZero x2] (x4 : DirichletCharacter ℂ x2), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → (3 : ℕ) ≤ x2 → x4 ≠ (1 : DirichletCharacter ℂ x2) → ‖∑ x8 ∈ Finset.Icc (1 : ℕ) ⌊x1⌋₊, ↑(ArithmeticFunction.vonMangoldt x8) * x4 ↑x8‖ ≤ √x1 * (Real.log x1 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x2 * Real.log x1 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x1 + (1 / 2 : ℝ) * Real.log ↑x2)) := by
  intro x1 x2 hx2 x4 h6 h3 hne
  by_cases hcut : x1 ≤ (10 : ℝ) ^ (12 : ℕ)
  · exact h1 x1 x2 x4 h6 hcut h3 hne
  · exact h2 x1 x2 x4 (lt_of_not_ge hcut) h3 hne

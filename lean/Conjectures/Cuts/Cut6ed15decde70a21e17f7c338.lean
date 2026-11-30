import Mathlib

-- child 1 zh: 在 GRH 下，当 y ≥ 10^8 且 d < √y 时，任意非主特征的扭曲 von Mangoldt 和的显式上界。
-- child 1 en: Under GRH, the twisted von Mangoldt bound for every non-principal character with d < sqrt y, for y at least 10^8.
-- child 2 zh: 在 GRH 下，同一上界在小范围 73.2 ≤ y < 10^8 且 d < √y 上成立。
-- child 2 en: Under GRH, the same bound on the small range 73.2 <= y < 10^8 with d < sqrt y.

theorem Conjectures.Cuts.Cut6ed15decde70a21e17f7c338
    (h₁ : ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 : ℕ) [x4 : NeZero x3] (x5 : DirichletCharacter ℂ x3), 73.2 ≤ x2 → (3 : ℕ) ≤ x3 → (↑x3 : ℝ) < √x2 → x5 ≠ (1 : DirichletCharacter ℂ x3) → (10 : ℝ) ^ (8 : ℕ) ≤ x2 → ‖∑ x9 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊, ↑(ArithmeticFunction.vonMangoldt x9) * x5 ↑x9‖ ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3)))
    (h₂ : ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 : ℕ) [x4 : NeZero x3] (x5 : DirichletCharacter ℂ x3), 73.2 ≤ x2 → (3 : ℕ) ≤ x3 → (↑x3 : ℝ) < √x2 → x5 ≠ (1 : DirichletCharacter ℂ x3) → x2 < (10 : ℝ) ^ (8 : ℕ) → ‖∑ x9 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊, ↑(ArithmeticFunction.vonMangoldt x9) * x5 ↑x9‖ ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3))) :
    ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 : ℕ) [x4 : NeZero x3] (x5 : DirichletCharacter ℂ x3), 73.2 ≤ x2 → (3 : ℕ) ≤ x3 → (↑x3 : ℝ) < √x2 → x5 ≠ (1 : DirichletCharacter ℂ x3) → ‖∑ x9 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊, ↑(ArithmeticFunction.vonMangoldt x9) * x5 ↑x9‖ ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3)) := by
  intro hG x q _ χ hy hq hqx hχ
  by_cases h8 : (10 : ℝ) ^ (8 : ℕ) ≤ x
  · exact h₁ hG x q χ hy hq hqx hχ h8
  · exact h₂ hG x q χ hy hq hqx hχ (not_le.mp h8)

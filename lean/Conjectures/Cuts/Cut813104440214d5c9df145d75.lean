import Mathlib

/-!
阈值选择理由：仓库现有唯一可用的零和界接口只在 x ≥ 10^8 且 q < √x 时成立，因此 10^8 恰好分开有现成机器的一侧与没有任何接口的有限区间 [73.2, 10^8)。
Reason for the threshold: the repository's only usable zero-sum bound interface works only when x ≥ 10^8 and q < √x, so 10^8 exactly separates the side with an existing machine from the finite interval [73.2, 10^8) with no interface.
-/

theorem Conjectures.Cuts.Cut813104440214d5c9df145d75
    (h₁ :
      (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ),
        (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) →
          DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) →
      ∀ (x2 : ℝ) (x3 : ℕ) [x4 : NeZero x3] (x5 : DirichletCharacter ℂ x3),
        (10 : ℝ) ^ (8 : ℕ) ≤ x2 →
        (3 : ℕ) ≤ x3 →
        ↑x3 < √x2 →
        x5 ≠ (1 : DirichletCharacter ℂ x3) →
        ‖∑ x10 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊,
            ↑(ArithmeticFunction.vonMangoldt x10) * x5 ↑x10‖ ≤
          √x2 *
            (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
              Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) +
              (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3))
    (h₂ :
      (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ),
        (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) →
          DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) →
      ∀ (x2 : ℝ) (x3 : ℕ) [x4 : NeZero x3] (x5 : DirichletCharacter ℂ x3),
        (73.2 : ℝ) ≤ x2 →
        x2 < (10 : ℝ) ^ (8 : ℕ) →
        (3 : ℕ) ≤ x3 →
        ↑x3 < √x2 →
        x5 ≠ (1 : DirichletCharacter ℂ x3) →
        ‖∑ x10 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊,
            ↑(ArithmeticFunction.vonMangoldt x10) * x5 ↑x10‖ ≤
          √x2 *
            (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
              Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) +
              (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3)) :
    (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ),
      (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) →
        DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) →
      ∀ (x2 : ℝ) (x3 : ℕ) [x4 : NeZero x3] (x5 : DirichletCharacter ℂ x3),
        (73.2 : ℝ) ≤ x2 →
        (3 : ℕ) ≤ x3 →
        ↑x3 < √x2 →
        x5 ≠ (1 : DirichletCharacter ℂ x3) →
        ‖∑ x10 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊,
            ↑(ArithmeticFunction.vonMangoldt x10) * x5 ↑x10‖ ≤
          √x2 *
            (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
              Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) +
              (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3) := by
  intro hGRH y d _ χ hy hd hdy hχ
  by_cases hcut : (10 : ℝ) ^ (8 : ℕ) ≤ y
  · exact h₁ hGRH y d χ hcut hd hdy hχ
  · exact h₂ hGRH y d χ hy (lt_of_not_ge hcut) hd hdy hχ

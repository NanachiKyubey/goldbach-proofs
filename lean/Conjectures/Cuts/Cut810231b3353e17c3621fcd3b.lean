import Mathlib

-- child 1 zh: 在 GRH 下处理模数不超过 x 的四次方根的情形。
-- child 1 en: Under GRH, handle moduli up to the fourth root of x.
-- child 2 zh: 在 GRH 下处理模数大于 x 的四次方根且不超过其平方根的情形。
-- child 2 en: Under GRH, handle moduli above the fourth root and up to the square root of x.
theorem Conjectures.Cuts.Cut810231b3353e17c3621fcd3b
    (h₁ : (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
        (1 / 2 : ℝ) < s.re → χ ≠ 1 ∨ s ≠ 1 → DirichletCharacter.LFunction χ s ≠ 0) →
      ∀ (x : ℝ) (d a : ℕ), 100 ≤ x → 3 ≤ d → a.Coprime d → (d : ℝ) ≤ √(√x) →
        |∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊ with n ≡ a [MOD d],
          ArithmeticFunction.vonMangoldt n - x / ↑d.totient| ≤
          √x * (Real.log x ^ 2 / (8 * Real.pi) + Real.log ↑d * Real.log x / (2 * Real.pi) +
            (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log ↑d))
    (h₂ : (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
        (1 / 2 : ℝ) < s.re → χ ≠ 1 ∨ s ≠ 1 → DirichletCharacter.LFunction χ s ≠ 0) →
      ∀ (x : ℝ) (d a : ℕ), 100 ≤ x → 3 ≤ d → a.Coprime d →
        √(√x) < (d : ℝ) → (d : ℝ) ≤ √x →
        |∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊ with n ≡ a [MOD d],
          ArithmeticFunction.vonMangoldt n - x / ↑d.totient| ≤
          √x * (Real.log x ^ 2 / (8 * Real.pi) + Real.log ↑d * Real.log x / (2 * Real.pi) +
            (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log ↑d)) :
    ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 x4 : ℕ), (100 : ℝ) ≤ x2 → (3 : ℕ) ≤ x3 → x4.Coprime x3 → ↑x3 ≤ √x2 → |∑ x9 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊ with x9 ≡ x4 [MOD x3], ArithmeticFunction.vonMangoldt x9 - x2 / ↑x3.totient| ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3)) := by
  intro hGRH x d a hx hd ha hdle
  by_cases hsmall : (d : ℝ) ≤ √(√x)
  · exact h₁ hGRH x d a hx hd ha hsmall
  · exact h₂ hGRH x d a hx hd ha (lt_of_not_ge hsmall) hdle

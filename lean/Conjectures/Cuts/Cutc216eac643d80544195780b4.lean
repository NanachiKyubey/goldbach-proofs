import Mathlib

-- Replace both sample premises with independent closed propositions.
-- Optional bilingual descriptions, one pair per premise:
-- For example, use child 1 zh: and child 1 en: in separate line comments.

-- child 1 zh: 在 GRH 假设下证明 100 ≤ x ≤ 10^8 时的误差界。
-- child 1 en: Prove the error bound under GRH for 100 ≤ x ≤ 10^8.
-- child 2 zh: 在 GRH 假设下证明 x > 10^8 时的误差界。
-- child 2 en: Prove the error bound under GRH for x > 10^8.
theorem Conjectures.Cuts.Cutc216eac643d80544195780b4
    (h₁ : (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
        (1 / 2 : ℝ) < s.re → χ ≠ (1 : DirichletCharacter ℂ q) ∨ s ≠ (1 : ℂ) →
        DirichletCharacter.LFunction χ s ≠ (0 : ℂ)) →
      ∀ (x : ℝ) (d a : ℕ), (100 : ℝ) ≤ x → x ≤ (100000000 : ℝ) →
        (3 : ℕ) ≤ d → a.Coprime d → ↑d ≤ √x →
        |∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊ with n ≡ a [MOD d],
          ArithmeticFunction.vonMangoldt n - x / ↑d.totient| ≤
          √x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
            Real.log ↑d * Real.log x / ((2 : ℝ) * Real.pi) +
            (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log ↑d))
    (h₂ : (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
        (1 / 2 : ℝ) < s.re → χ ≠ (1 : DirichletCharacter ℂ q) ∨ s ≠ (1 : ℂ) →
        DirichletCharacter.LFunction χ s ≠ (0 : ℂ)) →
      ∀ (x : ℝ) (d a : ℕ), (100000000 : ℝ) < x →
        (3 : ℕ) ≤ d → a.Coprime d → ↑d ≤ √x →
        |∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊ with n ≡ a [MOD d],
          ArithmeticFunction.vonMangoldt n - x / ↑d.totient| ≤
          √x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
            Real.log ↑d * Real.log x / ((2 : ℝ) * Real.pi) +
            (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log ↑d)) :
    ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 x4 : ℕ), (100 : ℝ) ≤ x2 → (3 : ℕ) ≤ x3 → x4.Coprime x3 → ↑x3 ≤ √x2 → |∑ x9 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊ with x9 ≡ x4 [MOD x3], ArithmeticFunction.vonMangoldt x9 - x2 / ↑x3.totient| ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3)) := by
  intro hGRH x d a hx hd ha hdx
  rcases le_or_gt x (100000000 : ℝ) with hxSmall | hxLarge
  · exact h₁ hGRH x d a hx hxSmall hd ha hdx
  · exact h₂ hGRH x d a hxLarge hd ha hdx

import Mathlib

-- child 1 en: Conditional GRH lower bound in the nontrivial small-modulus range q squared less than x.
-- child 1 zh: 小模数非平凡区间 q 平方小于 x 上算术级数 von Mangoldt 和的 GRH 单侧下界。
-- child 2 en: Unconditional elementary lower bound in the large-modulus range x at most q squared.
-- child 2 zh: 大模数区间 x 不超过 q 平方上算术级数 von Mangoldt 和的无条件初等单侧下界。
theorem Conjectures.Cuts.Cutba6d6c0bf5dc08671cac2825
    (h₁ : (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ),
        (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) →
          DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) →
      ∀ (x2 : ℝ) (x3 x4 : ℕ), (100 : ℝ) ≤ x2 → (3 : ℕ) ≤ x3 → x4.Coprime x3 → (x3 : ℝ) ^ (2 : ℕ) < x2 →
        -(√x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3)) ≤
          ∑ x8 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊ with x8 ≡ x4 [MOD x3], ArithmeticFunction.vonMangoldt x8 - x2 / ↑x3.totient)
    (h₂ : ∀ (x2 : ℝ) (x3 x4 : ℕ), (100 : ℝ) ≤ x2 → (3 : ℕ) ≤ x3 → x4.Coprime x3 → x2 ≤ (x3 : ℝ) ^ (2 : ℕ) →
      -(√x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3)) ≤
        ∑ x8 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊ with x8 ≡ x4 [MOD x3], ArithmeticFunction.vonMangoldt x8 - x2 / ↑x3.totient) :
    ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 x4 : ℕ), (100 : ℝ) ≤ x2 → (3 : ℕ) ≤ x3 → x4.Coprime x3 → -(√x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3)) ≤ ∑ x8 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊ with x8 ≡ x4 [MOD x3], ArithmeticFunction.vonMangoldt x8 - x2 / ↑x3.totient) := by
  intro hGRH x q a hx hq hcop
  rcases lt_or_ge ((q : ℝ) ^ (2 : ℕ)) x with hlt | hge
  · exact h₁ hGRH x q a hx hq hcop hlt
  · exact h₂ x q a hx hq hcop hge

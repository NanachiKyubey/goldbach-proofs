import Mathlib

-- Split the even moduli by their two-adic type: q = 2m with m odd, versus q divisible by four.
-- child 1 zh: 模数恰含一个因子 2 时，约化剩余系等同于模 m 的约化剩余系，用无四阶特征的显式估计。
-- child 1 en: Moduli with exactly one factor of two, whose reduced residues reduce to those modulo q / 2.
-- child 2 zh: 模数被 4 整除时出现四阶特征，需要单独的显式估计处理这些额外类。
-- child 2 en: Moduli divisible by four, where the extra two-adic classes and quartic characters appear.

theorem Conjectures.Cuts.Cut91787d09909cd3596d714cdd
    (h₁ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Even x1 → Odd (x1 / 2) → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (10 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → x3 ≤ (10 : ℕ) ^ (11 : ℕ) → |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3)
    (h₂ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Even x1 → ¬Odd (x1 / 2) → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (10 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → x3 ≤ (10 : ℕ) ^ (11 : ℕ) → |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Even x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (10 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → x3 ≤ (10 : ℕ) ^ (11 : ℕ) → |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3) := by
  intro x1 x2 x3 h3 h105 hev ha hcop h1e10 h1e12 h1e11
  by_cases ho : Odd (x1 / 2)
  · exact h₁ x1 x2 x3 h3 h105 hev ho ha hcop h1e10 h1e12 h1e11
  · exact h₂ x1 x2 x3 h3 h105 hev ho ha hcop h1e10 h1e12 h1e11

import Mathlib

-- child 1 zh: 小模数 q ≤ 10 情形下，n ≤ 10^12 的有限段（可用数值证书核验）。
-- child 1 en: finite segment n ≤ 10^12 for the small moduli q ≤ 10 (numeric certificates).
-- child 2 zh: 小模数 q ≤ 10 情形下，n > 10^12 的渐近尾段（交给解析估计）。
-- child 2 en: asymptotic tail n > 10^12 for the small moduli q ≤ 10 (analytic estimates).

theorem Conjectures.Cuts.Cutc58e9a9c7915f6e9c2b8899a
    (h₁ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) → x2 < x1 → x2.Coprime x1 →
      (8000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) →
      |∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1,
        ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3))
    (h₂ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) → x2 < x1 → x2.Coprime x1 →
      (8000000000 : ℕ) ≤ x3 → ¬ x3 ≤ (10 : ℕ) ^ (12 : ℕ) →
      |∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1,
        ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) → x2 < x1 → x2.Coprime x1 →
      (8000000000 : ℕ) ≤ x3 →
      |∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1,
        ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) := by
  intro x1 x2 x3 hqlo hqhi hlt hcop hn
  by_cases hcut : x3 ≤ (10 : ℕ) ^ (12 : ℕ)
  · exact h₁ x1 x2 x3 hqlo hqhi hlt hcop hn hcut
  · exact h₂ x1 x2 x3 hqlo hqhi hlt hcop hn hcut

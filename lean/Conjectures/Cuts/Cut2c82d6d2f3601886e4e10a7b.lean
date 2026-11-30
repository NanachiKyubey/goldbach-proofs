import Mathlib

-- child 1 zh: q 被 4 整除的 2-adic 层上，该单侧下界成立。
-- child 1 en: The one-sided bound holds on the 2-adic layer where 4 divides q.
-- child 2 zh: q ≡ 2 (mod 4) 的层上，该单侧下界成立。
-- child 2 en: The one-sided bound holds on the layer q ≡ 2 (mod 4).
theorem Conjectures.Cuts.Cut2c82d6d2f3601886e4e10a7b
    (h₁ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Even x1 → 4 ∣ x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3))
    (h₂ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Even x1 → ¬ 4 ∣ x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3))
    : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Even x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3)) := by
  intro x1 x2 x3 h3 h105 heven ha hcop hx
  by_cases h4 : 4 ∣ x1
  · exact h₁ x1 x2 x3 h3 h105 heven h4 ha hcop hx
  · exact h₂ x1 x2 x3 h3 h105 heven h4 ha hcop hx

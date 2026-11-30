import Mathlib

-- child 1 zh: 小模数段 3 ≤ q ≤ 30 上的单侧下界（可逐个模数枚举）。
-- child 1 en: The one-sided bound holds on the small-moduli range 3 <= q <= 30.
-- child 2 zh: 较大模数段 31 ≤ q ≤ 105 上的同一条下界。
-- child 2 en: The same one-sided bound holds on the larger-moduli range 31 <= q <= 105.
theorem Conjectures.Cuts.Cut912969f19d8c3f5633409d08
    (h₁ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (30 : ℕ) → x2 < x1 → x2.Coprime x1 → ↑((10 : ℕ) ^ (10 : ℕ)) / ↑x1.totient - ∑ x8 ∈ Finset.range ((10 : ℕ) ^ (10 : ℕ) + (1 : ℕ)) with x8 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x8 ≤ (180000 : ℝ))
    (h₂ : ∀ (x1 x2 x3 : ℕ), (31 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → ↑((10 : ℕ) ^ (10 : ℕ)) / ↑x1.totient - ∑ x8 ∈ Finset.range ((10 : ℕ) ^ (10 : ℕ) + (1 : ℕ)) with x8 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x8 ≤ (180000 : ℝ))
    : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → ↑((10 : ℕ) ^ (10 : ℕ)) / ↑x1.totient - ∑ x8 ∈ Finset.range ((10 : ℕ) ^ (10 : ℕ) + (1 : ℕ)) with x8 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x8 ≤ (180000 : ℝ)) := by
  intro x1 x2 x3 h3 h105 ha hcop
  by_cases hq : x1 ≤ 30
  · exact h₁ x1 x2 x3 h3 hq ha hcop
  · exact h₂ x1 x2 x3 (by omega) h105 ha hcop

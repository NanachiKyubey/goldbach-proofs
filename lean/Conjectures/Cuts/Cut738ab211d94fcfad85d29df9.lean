import Mathlib

-- child 1 zh: 小模数段 3 ≤ q ≤ 30 上，网格剩余类的 ψ 偏离不超过 2√y（可逐个模数枚举）。
-- child 1 en: On the small-moduli range 3 <= q <= 30 the grid psi deviation stays at most 2 sqrt(y).
-- child 2 zh: 较大模数段 31 ≤ q ≤ 105 上，同一偏离界成立。
-- child 2 en: The same deviation bound holds on the larger-moduli range 31 <= q <= 105.
theorem Conjectures.Cuts.Cut738ab211d94fcfad85d29df9
    (h₁ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (30 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → (1024 : ℕ) ∣ x3 - (8000000000 : ℕ) → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ (2 : ℝ) * √↑x3)
    (h₂ : ∀ (x1 x2 x3 : ℕ), (31 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → (1024 : ℕ) ∣ x3 - (8000000000 : ℕ) → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ (2 : ℝ) * √↑x3)
    : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → (1024 : ℕ) ∣ x3 - (8000000000 : ℕ) → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ (2 : ℝ) * √↑x3) := by
  intro x1 x2 x3 h3 h105 ha hcop h1 h2 hdvd
  by_cases hq : x1 ≤ 30
  · exact h₁ x1 x2 x3 h3 hq ha hcop h1 h2 hdvd
  · exact h₂ x1 x2 x3 (by omega) h105 ha hcop h1 h2 hdvd

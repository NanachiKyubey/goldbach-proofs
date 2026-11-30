import Mathlib

-- child 1 zh: 小模数段 3 ≤ q ≤ 30 上算术级数的显式 ψ 误差界（小模数逐个处理）。
-- child 1 en: The explicit psi error bound in progressions holds for the small moduli 3 <= q <= 30.
-- child 2 zh: 较大模数段 31 ≤ q ≤ 105 上同一条显式 ψ 误差界。
-- child 2 en: The same explicit psi error bound holds for the larger moduli 31 <= q <= 105.
theorem Conjectures.Cuts.Cut11500361ad634c153e47b23d
    (h₁ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (30 : ℕ) → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3))
    (h₂ : ∀ (x1 x2 x3 : ℕ), (31 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3))
    : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3)) := by
  intro x1 x2 x3 h3 h105 hlt hcop hx
  by_cases hq : x1 ≤ 30
  · exact h₁ x1 x2 x3 h3 hq hlt hcop hx
  · exact h₂ x1 x2 x3 (by omega) h105 hlt hcop hx

import Mathlib

-- child 1 zh: 偶数模数 4 层：q 偶且 q ≤ 4（即 q = 4）时，BMOR ψ 误差的双侧界成立。
-- child 1 en: Even modulus-4 layer: the two-sided BMOR psi error bound for even q with q <= 4, i.e. q = 4.
-- child 2 zh: 偶数模数 6 层：q 偶且 4 < q ≤ 6（即 q = 6）时，同一双侧界成立。
-- child 2 en: Even modulus-6 layer: the same bound for even q with 4 < q <= 6, i.e. q = 6.

theorem Conjectures.Cuts.Cut1a8451bd01709159fff9139f
    (h₁ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → Even x1 → x1 ≤ (10 : ℕ) → x1 ≤ (6 : ℕ) → x1 ≤ (4 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x13 ∈ Finset.range (x3 + (1 : ℕ)) with x13 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x13 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3))
    (h₂ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → Even x1 → x1 ≤ (10 : ℕ) → x1 ≤ (6 : ℕ) → (4 : ℕ) < x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x13 ∈ Finset.range (x3 + (1 : ℕ)) with x13 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x13 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → Even x1 → x1 ≤ (10 : ℕ) → x1 ≤ (6 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x13 ∈ Finset.range (x3 + (1 : ℕ)) with x13 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x13 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) := by
  intro x1 x2 x3 h3 h105 h30 hev h10 h6 hlt hcop hbig
  by_cases h4 : x1 ≤ (4 : ℕ)
  · exact h₁ x1 x2 x3 h3 h105 h30 hev h10 h6 h4 hlt hcop hbig
  · exact h₂ x1 x2 x3 h3 h105 h30 hev h10 h6 (by omega) hlt hcop hbig

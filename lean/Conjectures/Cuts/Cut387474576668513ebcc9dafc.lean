import Mathlib

-- child 1 zh: 小偶数模数层：3 ≤ q ≤ 10 且 q 为偶数时，BMOR ψ 误差的双侧界成立。
-- child 1 en: Small even-modulus layer: the two-sided BMOR psi error bound for even q with 3 <= q <= 10.
-- child 2 zh: 大偶数模数层：10 < q ≤ 30 且 q 为偶数时，同一双侧界成立。
-- child 2 en: Large even-modulus layer: the same two-sided bound for even q with 10 < q <= 30.

theorem Conjectures.Cuts.Cut387474576668513ebcc9dafc
    (h₁ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → Even x1 → x1 ≤ (10 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3))
    (h₂ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → Even x1 → (10 : ℕ) < x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → Even x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) := by
  intro x1 x2 x3 h3 h105 h30 hev hlt hcop hbig
  by_cases hsmall : x1 ≤ (10 : ℕ)
  · exact h₁ x1 x2 x3 h3 h105 h30 hev hsmall hlt hcop hbig
  · exact h₂ x1 x2 x3 h3 h105 h30 hev (by omega) hlt hcop hbig

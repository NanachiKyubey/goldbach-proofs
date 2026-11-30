import Mathlib

-- child 1 zh: 偶数小模数层（q ≤ 6）：3 ≤ q ≤ 10 且 q 偶、q ≤ 6 时，BMOR ψ 误差的双侧界成立。
-- child 1 en: Even small-modulus layer with q <= 6: the two-sided BMOR psi error bound for even q with 3 <= q <= 10 and q <= 6.
-- child 2 zh: 偶数小模数层（6 < q ≤ 10）：同一双侧界在 6 < q ≤ 10 且 q 偶时成立。
-- child 2 en: Even small-modulus layer with 6 < q <= 10: the same bound for even q in (6, 10].

theorem Conjectures.Cuts.Cut47d72c0addccf628a2ac1264
    (h₁ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → Even x1 → x1 ≤ (10 : ℕ) → x1 ≤ (6 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3))
    (h₂ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → Even x1 → x1 ≤ (10 : ℕ) → (6 : ℕ) < x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → Even x1 → x1 ≤ (10 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) := by
  intro x1 x2 x3 h3 h105 h30 hev h10 hlt hcop hbig
  by_cases h6 : x1 ≤ (6 : ℕ)
  · exact h₁ x1 x2 x3 h3 h105 h30 hev h10 h6 hlt hcop hbig
  · exact h₂ x1 x2 x3 h3 h105 h30 hev h10 (by omega) hlt hcop hbig

import Mathlib

-- child 1 zh: 偶数中段层（q ≤ 16）：q 偶且 10 < q ≤ 16 时，BMOR ψ 误差的双侧界成立。
-- child 1 en: Even middle-band layer with q <= 16: the two-sided BMOR psi error bound for even q in (10, 16].
-- child 2 zh: 偶数中段层（16 < q ≤ 20）：同一双侧界在 16 < q ≤ 20 且 q 偶时成立。
-- child 2 en: Even middle-band layer with 16 < q <= 20: the same bound for even q in (16, 20].

theorem Conjectures.Cuts.Cutf47b6dc6a01f9adf43dd71f5
    (h₁ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → Even x1 → (10 : ℕ) < x1 → x1 ≤ (20 : ℕ) → x1 ≤ (16 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x13 ∈ Finset.range (x3 + (1 : ℕ)) with x13 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x13 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3))
    (h₂ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → Even x1 → (10 : ℕ) < x1 → x1 ≤ (20 : ℕ) → (16 : ℕ) < x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x13 ∈ Finset.range (x3 + (1 : ℕ)) with x13 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x13 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → Even x1 → (10 : ℕ) < x1 → x1 ≤ (20 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x13 ∈ Finset.range (x3 + (1 : ℕ)) with x13 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x13 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) := by
  intro x1 x2 x3 h3 h105 h30 hev h10 h20 hlt hcop hbig
  by_cases h16 : x1 ≤ (16 : ℕ)
  · exact h₁ x1 x2 x3 h3 h105 h30 hev h10 h20 h16 hlt hcop hbig
  · exact h₂ x1 x2 x3 h3 h105 h30 hev h10 h20 (by omega) hlt hcop hbig

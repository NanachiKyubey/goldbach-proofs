import Mathlib

-- child 1 zh: 偶数中模数层（q ≤ 20）：3 ≤ q ≤ 30、q 偶且 10 < q ≤ 20 时，BMOR ψ 误差的双侧界成立。
-- child 1 en: Even mid-modulus layer with q <= 20: the two-sided BMOR psi error bound for even q in (10, 20].
-- child 2 zh: 偶数大模数层（20 < q ≤ 30）：同一双侧界在 20 < q ≤ 30 且 q 偶时成立。
-- child 2 en: Even large-modulus layer with 20 < q <= 30: the same bound for even q in (20, 30].

theorem Conjectures.Cuts.Cut0e72b692db18160c178c8c9e
    (h₁ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → Even x1 → (10 : ℕ) < x1 → x1 ≤ (20 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3))
    (h₂ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → Even x1 → (10 : ℕ) < x1 → (20 : ℕ) < x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → Even x1 → (10 : ℕ) < x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) := by
  intro x1 x2 x3 h3 h105 h30 hev h10 hlt hcop hbig
  by_cases h20 : x1 ≤ (20 : ℕ)
  · exact h₁ x1 x2 x3 h3 h105 h30 hev h10 h20 hlt hcop hbig
  · exact h₂ x1 x2 x3 h3 h105 h30 hev h10 (by omega) hlt hcop hbig

import Mathlib

-- child 1 zh: 偶数低段层（q ≤ 12）：q 偶且 10 < q ≤ 12 时，BMOR ψ 误差的双侧界成立。
-- child 1 en: Even lower-band layer with q <= 12: the two-sided BMOR psi error bound for even q in (10, 12].
-- child 2 zh: 偶数中段层（12 < q ≤ 16）：同一双侧界在 12 < q ≤ 16 且 q 偶时成立。
-- child 2 en: Even middle-band layer with 12 < q <= 16: the same bound for even q in (12, 16].

theorem Conjectures.Cuts.Cut90aaaa2820ca98ca90792b99
    (h₁ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → Even x1 → (10 : ℕ) < x1 → x1 ≤ (20 : ℕ) → x1 ≤ (16 : ℕ) → x1 ≤ (12 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x14 ∈ Finset.range (x3 + (1 : ℕ)) with x14 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x14 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3))
    (h₂ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → Even x1 → (10 : ℕ) < x1 → x1 ≤ (20 : ℕ) → x1 ≤ (16 : ℕ) → (12 : ℕ) < x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x14 ∈ Finset.range (x3 + (1 : ℕ)) with x14 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x14 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → Even x1 → (10 : ℕ) < x1 → x1 ≤ (20 : ℕ) → x1 ≤ (16 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x14 ∈ Finset.range (x3 + (1 : ℕ)) with x14 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x14 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) := by
  intro x1 x2 x3 h3 h105 h30 hev h10 h20 h16 hlt hcop hbig
  by_cases h12 : x1 ≤ (12 : ℕ)
  · exact h₁ x1 x2 x3 h3 h105 h30 hev h10 h20 h16 h12 hlt hcop hbig
  · exact h₂ x1 x2 x3 h3 h105 h30 hev h10 h20 h16 (by omega) hlt hcop hbig

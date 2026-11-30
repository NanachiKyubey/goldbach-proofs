import Mathlib

-- child 1 zh: 偶模数层：3 ≤ q ≤ 30 且 q 为偶数时，BMOR ψ 误差的双侧界成立（q 含 2 的幂，需单独处理 2-部分）。
-- child 1 en: Even-modulus layer: the two-sided BMOR psi error bound for even q with 3 <= q <= 30 (q carries a power of two, handled separately).
-- child 2 zh: 奇模数层：3 ≤ q ≤ 30 且 q 为奇数时，同一双侧界成立（可经 CRT 归约到奇素数幂）。
-- child 2 en: Odd-modulus layer: the same two-sided bound for odd q with 3 <= q <= 30 (reducible to odd prime powers by CRT).

theorem Conjectures.Cuts.Cut39dfd815f04243ea7d08b0ac
    (h₁ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → Even x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3))
    (h₂ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → Odd x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) := by
  intro x1 x2 x3 h3 h105 h30 hlt hcop hbig
  by_cases hev : Even x1
  · exact h₁ x1 x2 x3 h3 h105 h30 hev hlt hcop hbig
  · have hodd : Odd x1 := by
      rw [Nat.odd_iff, Nat.even_iff] at *
      omega
    exact h₂ x1 x2 x3 h3 h105 h30 hodd hlt hcop hbig

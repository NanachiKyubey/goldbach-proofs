import Mathlib

-- child 1 zh: 模数 q ≡ 2 (mod 4) 的情形：q = 2m 且 m 为奇数。与 q 互素的 a 为奇数，n ≡ a (mod 2m) 等价于 n 为奇数且 n ≡ a (mod m)，并且 φ(2m) = φ(m)。所以 ψ(x;2m,a) 与奇模数 ψ(x;m,a) 只差 2 的幂项，总量至多 log x，可借用奇模数一侧同一 x 范围的数值核验。
-- child 1 en: Moduli q ≡ 2 (mod 4), i.e. q = 2m with m odd. A residue a coprime to q is odd, n ≡ a (mod 2m) iff n is odd and n ≡ a (mod m), and φ(2m) = φ(m). So ψ(x;2m,a) differs from the odd-modulus ψ(x;m,a) only by powers of 2, at most log x in total, and can reuse the odd-modulus numerical check on the same x range.
-- child 2 zh: 模数被 4 整除的情形：q ∈ {4, 8, …, 104} 的 26 个模数。它们不能约化到奇模数，需要在 10¹⁰ ≤ x ≤ 10¹² 上直接核验。
-- child 2 en: Moduli divisible by 4: the 26 moduli q in {4, 8, …, 104}. They do not reduce to odd moduli and need a direct check on 10¹⁰ ≤ x ≤ 10¹².

theorem Conjectures.Cuts.Cutba97646858407a3ae05d3e35
    (h₁ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Even x1 → ¬ (4 : ℕ) ∣ x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (10 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3)
    (h₂ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Even x1 → (4 : ℕ) ∣ x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (10 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Even x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (10 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3) := by
  intro x1 x2 x3 hlo hhi hev hlt hcop hx hx'
  by_cases h4 : (4 : ℕ) ∣ x1
  · exact h₂ x1 x2 x3 hlo hhi hev h4 hlt hcop hx hx'
  · exact h₁ x1 x2 x3 hlo hhi hev h4 hlt hcop hx hx'

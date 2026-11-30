import Mathlib

-- child 1 zh: 奇素数模数层：3 ≤ q ≤ 30 且 q 为奇素数时，BMOR ψ 误差的双侧界成立。
-- child 1 en: Odd prime-modulus layer: the two-sided BMOR psi error bound for odd prime q with 3 <= q <= 30.
-- child 2 zh: 奇合数模数层：3 ≤ q ≤ 30 且 q 为奇合数时，同一双侧界成立（可经 CRT 归约到素数幂）。
-- child 2 en: Odd composite-modulus layer: the same bound for odd composite q with 3 <= q <= 30 (reducible to prime powers by CRT).

theorem Conjectures.Cuts.Cutd642d28c380fc70e1d257978
    (h₁ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → Odd x1 → Nat.Prime x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3))
    (h₂ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → Odd x1 → ¬ Nat.Prime x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → Odd x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) := by
  intro x1 x2 x3 h3 h105 h30 hodd hlt hcop hbig
  by_cases hp : Nat.Prime x1
  · exact h₁ x1 x2 x3 h3 h105 h30 hodd hp hlt hcop hbig
  · exact h₂ x1 x2 x3 h3 h105 h30 hodd hp hlt hcop hbig

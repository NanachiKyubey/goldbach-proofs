import Mathlib

-- child 1 zh: 在 GRH 下，有限块区间 L = ⌊log₂(101N/800)⌋ ≤ 139（对应 69 个零浮点证书有限块 L ∈ [71, 139]）内的每个偶数 N > (2¹³ − 2)·2⁶¹ + 4·10¹⁸ 均为两素数加 12 个正二幂之和。
-- child 1 en: Under GRH, every even N > (2^13 - 2)*2^61 + 4*10^18 in the 69 finite certificate slabs L = floor(log_2(101N/800)) <= 139 is two primes plus 12 positive powers of two.
-- child 2 zh: 在 GRH 下，渐近尾部 L = ⌊log₂(101N/800)⌋ ≥ 140（对应 Collatz-Wielandt 尾部界）内的每个偶数 N > (2¹³ − 2)·2⁶¹ + 4·10¹⁸ 均为两素数加 12 个正二幂之和。
-- child 2 en: Under GRH, every even N > (2^13 - 2)*2^61 + 4*10^18 in the Collatz-Wielandt asymptotic tail L = floor(log_2(101N/800)) >= 140 is two primes plus 12 positive powers of two.
theorem Conjectures.Cuts.Cute7a9bc743dedb9121a58bcf7 :
    ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → ∀ N : ℕ, (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N → Even N → Nat.log 2 (101 * N / 800) ≤ 139 → (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 12 → ℕ, N = p + q + ∑ i : Fin 12, 2 ^ (a i + 1))) →
    ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → ∀ N : ℕ, (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N → Even N → 140 ≤ Nat.log 2 (101 * N / 800) → (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 12 → ℕ, N = p + q + ∑ i : Fin 12, 2 ^ (a i + 1))) →
    ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → ∀ N : ℕ, (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N → Even N → (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 12 → ℕ, N = p + q + ∑ i : Fin 12, 2 ^ (a i + 1))) := by
  intro h₁ h₂ hgrh N hN hEven
  by_cases hL : Nat.log 2 (101 * N / 800) ≤ 139
  · exact h₁ hgrh N hN hEven hL
  · exact h₂ hgrh N hN hEven (by omega)

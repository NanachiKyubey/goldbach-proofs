import Mathlib

-- child 1 zh: 二分桥：在二元哥德巴赫数据（到 4·10¹⁸）下，对 28 ≤ N ≤ (2¹³-2)·2⁶¹+4·10¹⁸ 的偶数 N，把哥德巴赫表示补上十二个 2 即得 Linnik 型表示。
-- child 1 en: Binary bridge: from the binary Goldbach data up to 4e18, every even N in the bounded range is a sum of two primes plus twelve powers of two.
-- child 2 zh: 高区：同一阈值之上的偶数 N，在 Dirichlet L 函数 GRH 下由解析论证给出表示。
-- child 2 en: High range: above the same threshold the representation comes from the analytic argument under GRH for Dirichlet L-functions.

theorem Conjectures.Cuts.Cut5f8c85d1d2faa2cbc226af2a
    (h₁ : ((∀ n : ℕ, 4 ≤ n → n ≤ 4 * 10 ^ 18 → Even n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q) → ∀ N : ℕ, 28 ≤ N → N ≤ (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 → Even N → (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 12 → ℕ, N = p + q + ∑ i : Fin 12, 2 ^ (a i + 1))))
    (h₂ : ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → ∀ N : ℕ, (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N → Even N → (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 12 → ℕ, N = p + q + ∑ i : Fin 12, 2 ^ (a i + 1)))) :
    ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → (∀ n : ℕ, 4 ≤ n → n ≤ 4 * 10 ^ 18 → Even n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q) → ∀ N : ℕ, 28 ≤ N → Even N → (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 12 → ℕ, N = p + q + ∑ i : Fin 12, 2 ^ (a i + 1))) := by
  intro hGRH hG N hN hEven
  by_cases hcut : N ≤ (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18
  · exact h₁ hG N hN hcut hEven
  · exact h₂ hGRH N (lt_of_not_ge hcut) hEven

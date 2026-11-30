import Mathlib

/-!
# Cut: split L-goldbach-linnik-twelve-all-even-grh by the residue class of N modulo 4

The frozen target, under the GRH zero-freeness input and the bounded-even
two-prime input, asserts that every even N >= 28 is a sum of two primes and
twelve powers of two. An even N is either divisible by 4 or congruent to 2
modulo 4, so the target is recovered from two residue-class-restricted
statements by a case split on `N % 4`. Each premise is a closed proposition
strictly weaker than the frozen statement on its class, and neither alone
covers every even N, so this is a genuine two-premise reduction.

This differs from the existing range-reduction cut of this target (which splits
the binary bridge and the high range): here the split dimension is the residue
class of N modulo 4.
-/

-- child 1 zh: 被 4 整除的 N：在 GRH 零点输入与有界偶数两素数输入下，每个不小于 28 且被 4 整除的 N 都是两素数加十二个二的正整数次幂之和。
-- child 1 en: N divisible by 4: under the GRH input and the bounded-even two-prime input, every N >= 28 with 4 | N is a sum of two primes and twelve powers of two.
-- child 2 zh: 模 4 余 2 的 N：在同样的两个输入下，每个不小于 28 且模 4 余 2 的 N 都是两素数加十二个二的正整数次幂之和。
-- child 2 en: N congruent to 2 modulo 4: under the same two inputs, every N >= 28 with N % 4 = 2 is a sum of two primes and twelve powers of two.

theorem Conjectures.Cuts.Cut34f72b978bb06c14ba6dc75d
    (h₁ : (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → (∀ n : ℕ, 4 ≤ n → n ≤ 4 * 10 ^ 18 → Even n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q) → ∀ N : ℕ, 28 ≤ N → 4 ∣ N → (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 12 → ℕ, N = p + q + ∑ i : Fin 12, 2 ^ (a i + 1)))
    (h₂ : (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → (∀ n : ℕ, 4 ≤ n → n ≤ 4 * 10 ^ 18 → Even n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q) → ∀ N : ℕ, 28 ≤ N → N % 4 = 2 → (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 12 → ℕ, N = p + q + ∑ i : Fin 12, 2 ^ (a i + 1))) :
    ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → (∀ n : ℕ, 4 ≤ n → n ≤ 4 * 10 ^ 18 → Even n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q) → ∀ N : ℕ, 28 ≤ N → Even N → (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 12 → ℕ, N = p + q + ∑ i : Fin 12, 2 ^ (a i + 1))) := by
  intro hGRH hEven N hN hEvenN
  have hmod : N % 4 = 0 ∨ N % 4 = 2 := by
    rw [even_iff_two_dvd] at hEvenN
    obtain ⟨k, rfl⟩ := hEvenN
    omega
  rcases hmod with h0 | h2
  · exact h₁ hGRH hEven N hN (Nat.dvd_of_mod_eq_zero h0)
  · exact h₂ hGRH hEven N hN h2

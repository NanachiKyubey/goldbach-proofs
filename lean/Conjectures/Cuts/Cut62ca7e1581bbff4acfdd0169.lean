import Mathlib
import Conjectures.Goldbach.LinnikTwelveBinaryBridge

-- LinnikTwelveBinaryBridge resolves 4 * 10 ^ 18 < N ≤ (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18
-- from binary Goldbach up to 4 * 10 ^ 18, leaving only GRH-driven ranges above the bridge cutoff.
-- child 1 zh: 在 GRH 下，桥接上界 (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 以上至 2 ^ 100 的所有偶数可表为两素数加十二个正指数二幂之和。
-- child 1 en: Under GRH, every even integer above the binary-bridge cutoff through 2 ^ 100 is a sum of two primes and twelve positive powers of two.
-- child 2 zh: 在 GRH 下，大于 2 ^ 100 的所有偶数可表为两素数加十二个正指数二幂之和。
-- child 2 en: Under GRH, every even integer above 2 ^ 100 is a sum of two primes and twelve positive powers of two.

theorem Conjectures.Cuts.Cut62ca7e1581bbff4acfdd0169
    (h₁ : (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) →
      ∀ N : ℕ, (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N → N ≤ 2 ^ 100 → Even N →
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
        ∃ a : Fin 12 → ℕ, N = p + q + ∑ i : Fin 12, 2 ^ (a i + 1))
    (h₂ : (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) →
      ∀ N : ℕ, 2 ^ 100 < N → Even N →
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
        ∃ a : Fin 12 → ℕ, N = p + q + ∑ i : Fin 12, 2 ^ (a i + 1)) :
    ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → (∀ (x2 : ℕ), (4 : ℕ) ≤ x2 → x2 ≤ (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) → Even x2 → ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ x2 = x6 + x7) → ∀ (x3 : ℕ), (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x3 → Even x3 → ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ ∃ (x8 : Fin (12 : ℕ) → ℕ), x3 = x6 + x7 + ∑ x9 : Fin (12 : ℕ), (2 : ℕ) ^ (x8 x9 + (1 : ℕ))) := by
  intro hGRH hLow N hN4e18 hEven
  by_cases hmid : N ≤ (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18
  · exact Conjectures.Goldbach.LinnikTwelveBinaryBridge hLow N (by omega) hmid hEven
  · by_cases h100 : N ≤ 2 ^ 100
    · exact h₁ hGRH N (lt_of_not_ge hmid) h100 hEven
    · exact h₂ hGRH N (lt_of_not_ge h100) hEven

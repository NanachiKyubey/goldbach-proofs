import Mathlib

-- Cut of `L-goldbach-cut-c4f950b2042f7284b79759c8` (the reversed-order six-power representation).
--
-- The ordered form below keeps the two primes sorted as p ≤ q; the second premise only
-- swaps them, which leaves the power sum and the equation untouched.
--
-- child 1 zh: 有序版本：存在阈值，使每个充分大的偶数都是两个素数（p ≤ q）与六个二的正整数次幂之和。
-- child 1 en: Ordered form: for all large even N there are primes p ≤ q and six positive binary exponents with N = p + q + sum 2^(a_i+1).
-- child 2 zh: 交换两个素数即可把 p ≤ q 的见证变成 q ≤ p 的见证（幂和与等式不变）。
-- child 2 en: Swapping the two primes turns a p ≤ q witness into a q ≤ p witness, keeping the power sum fixed.

theorem Conjectures.Cuts.Cutb4145f0bb21a120c82f963cc
    (h₁ : ∃ (N₀ : ℕ), ∀ (N : ℕ), N₀ ≤ N → Even N →
      ∃ (p q : ℕ), Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧
        ∃ (a : Fin 6 → ℕ), N = p + q + ∑ i : Fin 6, 2 ^ (a i + 1))
    (h₂ : ∀ (N : ℕ),
      (∃ (p q : ℕ), Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧
        ∃ (a : Fin 6 → ℕ), N = p + q + ∑ i : Fin 6, 2 ^ (a i + 1)) →
      (∃ (p q : ℕ), Nat.Prime p ∧ Nat.Prime q ∧ q ≤ p ∧
        ∃ (a : Fin 6 → ℕ), N = p + q + ∑ i : Fin 6, 2 ^ (a i + 1))) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 →
      ∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧
        ∃ (x7 : Fin (6 : ℕ) → ℕ), x2 = x5 + x6 + ∑ x8 : Fin (6 : ℕ), (2 : ℕ) ^ (x7 x8 + (1 : ℕ)) ∧ x6 ≤ x5) := by
  obtain ⟨N₀, hN⟩ := h₁
  refine ⟨N₀, fun N hle hEven => ?_⟩
  obtain ⟨p, q, hp, hq, hpq, a, hEq⟩ := hN N hle hEven
  obtain ⟨p', q', hp', hq', hqp', a', hEq'⟩ := h₂ N ⟨p, q, hp, hq, hpq, a, hEq⟩
  exact ⟨p', q', hp', hq', a', hEq', hqp'⟩

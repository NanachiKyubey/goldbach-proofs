import Mathlib

-- child 1 zh: 尾段中的三倍子类：对 10¹² 以上且被 3 整除的偶数 N，N 可写成两个素数加五个二幂之和。
-- child 1 en: Multiples of three in the tail: every even N above 10^12 that is divisible by three is two primes plus five powers of two.
-- child 2 zh: 尾段中的非三倍子类：对 10¹² 以上且不被 3 整除的偶数 N，N 可写成两个素数加五个二幂之和。
-- child 2 en: Nonmultiples of three in the tail: every even N above 10^12 not divisible by three is two primes plus five powers of two.

theorem Conjectures.Cuts.Cut5fb409a2f0809e1fc2c14c31
    (h₁ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (10 : ℕ) ^ (12 : ℕ) < x2 → Even x2 → 3 ∣ x2 → ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ ∃ (x8 : Fin (5 : ℕ) → ℕ), x2 = x6 + x7 + ∑ x9 : Fin (5 : ℕ), (2 : ℕ) ^ (x8 x9 + (1 : ℕ)))
    (h₂ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (10 : ℕ) ^ (12 : ℕ) < x2 → Even x2 → ¬ 3 ∣ x2 → ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ ∃ (x8 : Fin (5 : ℕ) → ℕ), x2 = x6 + x7 + ∑ x9 : Fin (5 : ℕ), (2 : ℕ) ^ (x8 x9 + (1 : ℕ))) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (10 : ℕ) ^ (12 : ℕ) < x2 → Even x2 → ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ ∃ (x8 : Fin (5 : ℕ) → ℕ), x2 = x6 + x7 + ∑ x9 : Fin (5 : ℕ), (2 : ℕ) ^ (x8 x9 + (1 : ℕ))) := by
  obtain ⟨N₁, hN₁⟩ := h₁
  obtain ⟨N₂, hN₂⟩ := h₂
  refine ⟨max N₁ N₂, ?_⟩
  intro N hN hbig hEven
  by_cases h : 3 ∣ N
  · exact hN₁ N (le_trans (le_max_left _ _) hN) hbig hEven h
  · exact hN₂ N (le_trans (le_max_right _ _) hN) hbig hEven h

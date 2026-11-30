import Mathlib

-- child 1 zh: 大范围中的三倍子类：对超过 2·10¹² 且被 3 整除的偶数 N，N 可写成两个素数加五个二幂之和。
-- child 1 en: Multiples of three in the large range: every even N above 2e12 divisible by three is two primes plus five powers of two.
-- child 2 zh: 大范围中的非三倍子类：对超过 2·10¹² 且不被 3 整除的偶数 N，N 可写成两个素数加五个二幂之和。
-- child 2 en: Nonmultiples of three in the large range: every even N above 2e12 not divisible by three is two primes plus five powers of two.

theorem Conjectures.Cuts.Cut1eb4092310c66e1207555694
    (h₁ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (2000000000000 : ℕ) < x2 → (10 : ℕ) ^ (12 : ℕ) < x2 → Even x2 → 3 ∣ x2 → ∃ (x7 : ℕ) (x8 : ℕ), Nat.Prime x7 ∧ Nat.Prime x8 ∧ ∃ (x9 : Fin (5 : ℕ) → ℕ), x2 = x7 + x8 + ∑ x10 : Fin (5 : ℕ), (2 : ℕ) ^ (x9 x10 + (1 : ℕ)))
    (h₂ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (2000000000000 : ℕ) < x2 → (10 : ℕ) ^ (12 : ℕ) < x2 → Even x2 → ¬ 3 ∣ x2 → ∃ (x7 : ℕ) (x8 : ℕ), Nat.Prime x7 ∧ Nat.Prime x8 ∧ ∃ (x9 : Fin (5 : ℕ) → ℕ), x2 = x7 + x8 + ∑ x10 : Fin (5 : ℕ), (2 : ℕ) ^ (x9 x10 + (1 : ℕ))) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (2000000000000 : ℕ) < x2 → (10 : ℕ) ^ (12 : ℕ) < x2 → Even x2 → ∃ (x7 : ℕ) (x8 : ℕ), Nat.Prime x7 ∧ Nat.Prime x8 ∧ ∃ (x9 : Fin (5 : ℕ) → ℕ), x2 = x7 + x8 + ∑ x10 : Fin (5 : ℕ), (2 : ℕ) ^ (x9 x10 + (1 : ℕ))) := by
  obtain ⟨N₁, hN₁⟩ := h₁
  obtain ⟨N₂, hN₂⟩ := h₂
  refine ⟨max N₁ N₂, ?_⟩
  intro N hN hbig hbig2 hEven
  by_cases h : 3 ∣ N
  · exact hN₁ N (le_trans (le_max_left _ _) hN) hbig hbig2 hEven h
  · exact hN₂ N (le_trans (le_max_right _ _) hN) hbig hbig2 hEven h

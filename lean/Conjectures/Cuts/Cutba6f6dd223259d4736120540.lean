import Mathlib

-- child 1 zh: 三倍子类的有界段：10¹² 以上、4·10¹⁸ 以下且被 3 整除的偶数 N 可写成两个素数加五个二幂之和。
-- child 1 en: Bounded part of the multiples-of-three class: every even N between 10^12 and 4e18 divisible by three is two primes plus five powers of two.
-- child 2 zh: 三倍子类的高段：4·10¹⁸ 以上且被 3 整除的偶数 N 可写成两个素数加五个二幂之和。
-- child 2 en: Upper part of the multiples-of-three class: every even N above 4e18 divisible by three is two primes plus five powers of two.

theorem Conjectures.Cuts.Cutba6f6dd223259d4736120540
    (h₁ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (10 : ℕ) ^ (12 : ℕ) < x2 → x2 ≤ 4000000000000000000 → Even x2 → (3 : ℕ) ∣ x2 → ∃ (x7 : ℕ) (x8 : ℕ), Nat.Prime x7 ∧ Nat.Prime x8 ∧ ∃ (x9 : Fin (5 : ℕ) → ℕ), x2 = x7 + x8 + ∑ x10 : Fin (5 : ℕ), (2 : ℕ) ^ (x9 x10 + (1 : ℕ)))
    (h₂ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (10 : ℕ) ^ (12 : ℕ) < x2 → 4000000000000000000 < x2 → Even x2 → (3 : ℕ) ∣ x2 → ∃ (x7 : ℕ) (x8 : ℕ), Nat.Prime x7 ∧ Nat.Prime x8 ∧ ∃ (x9 : Fin (5 : ℕ) → ℕ), x2 = x7 + x8 + ∑ x10 : Fin (5 : ℕ), (2 : ℕ) ^ (x9 x10 + (1 : ℕ))) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (10 : ℕ) ^ (12 : ℕ) < x2 → Even x2 → (3 : ℕ) ∣ x2 → ∃ (x7 : ℕ) (x8 : ℕ), Nat.Prime x7 ∧ Nat.Prime x8 ∧ ∃ (x9 : Fin (5 : ℕ) → ℕ), x2 = x7 + x8 + ∑ x10 : Fin (5 : ℕ), (2 : ℕ) ^ (x9 x10 + (1 : ℕ))) := by
  obtain ⟨N₁, hN₁⟩ := h₁
  obtain ⟨N₂, hN₂⟩ := h₂
  refine ⟨max N₁ N₂, ?_⟩
  intro N hN hbig hEven h3
  by_cases h : N ≤ 4000000000000000000
  · exact hN₁ N (le_trans (le_max_left _ _) hN) hbig h hEven h3
  · exact hN₂ N (le_trans (le_max_right _ _) hN) hbig (lt_of_not_ge h) hEven h3

import Mathlib

-- child 1 zh: 三倍子类：存在起点，使每个被 3 整除的偶数 N 可写成两个素数加五个二幂之和，且两素数有序。
-- child 1 en: Multiples of three: there is a threshold beyond which every even N divisible by three is two ordered primes plus five powers of two.
-- child 2 zh: 非三倍子类：存在起点，使每个不被 3 整除的偶数 N 可写成两个素数加五个二幂之和，且两素数有序。
-- child 2 en: Nonmultiples of three: there is a threshold beyond which every even N not divisible by three is two ordered primes plus five powers of two.

theorem Conjectures.Cuts.Cuta73ada74a08672f5db9a9519
    (h₁ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → 3 ∣ x2 → ∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧ ∃ (x7 : Fin (5 : ℕ) → ℕ), x2 = x5 + x6 + ∑ x8 : Fin (5 : ℕ), (2 : ℕ) ^ (x7 x8 + (1 : ℕ)) ∧ x5 ≤ x6)
    (h₂ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → ¬ 3 ∣ x2 → ∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧ ∃ (x7 : Fin (5 : ℕ) → ℕ), x2 = x5 + x6 + ∑ x8 : Fin (5 : ℕ), (2 : ℕ) ^ (x7 x8 + (1 : ℕ)) ∧ x5 ≤ x6) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → ∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧ ∃ (x7 : Fin (5 : ℕ) → ℕ), x2 = x5 + x6 + ∑ x8 : Fin (5 : ℕ), (2 : ℕ) ^ (x7 x8 + (1 : ℕ)) ∧ x5 ≤ x6) := by
  obtain ⟨N₁, hN₁⟩ := h₁
  obtain ⟨N₂, hN₂⟩ := h₂
  refine ⟨max N₁ N₂, ?_⟩
  intro N hN hEven
  by_cases h : 3 ∣ N
  · exact hN₁ N (le_trans (le_max_left _ _) hN) hEven h
  · exact hN₂ N (le_trans (le_max_right _ _) hN) hEven h

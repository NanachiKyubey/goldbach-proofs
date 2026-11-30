import Mathlib

-- child 1 zh: 模 8 余 2 的偶目标：存在起点，使每个不小于它的 8k+2 型偶数可表为两个素数与六个二的正整数次幂之和。
-- child 1 en: For the even targets congruent to 2 modulo 8: some origin works so every such even at or above it is a sum of two primes and six positive powers of two.
-- child 2 zh: 模 8 余 6 的偶目标：存在起点，使每个不小于它的 8k+6 型偶数可表为两个素数与六个二的正整数次幂之和。
-- child 2 en: For the even targets congruent to 6 modulo 8: some origin works so every such even at or above it is a sum of two primes and six positive powers of two.
theorem Conjectures.Cuts.Cut936ac936737e08f6f918a9ac
    (two :
      ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → x2 % (8 : ℕ) = (2 : ℕ) →
        ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ ∃ (x8 : Fin (6 : ℕ) → ℕ), x2 = x6 + x7 + ∑ x9 : Fin (6 : ℕ), (2 : ℕ) ^ (x8 x9 + (1 : ℕ)))
    (six :
      ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → x2 % (8 : ℕ) = (6 : ℕ) →
        ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ ∃ (x8 : Fin (6 : ℕ) → ℕ), x2 = x6 + x7 + ∑ x9 : Fin (6 : ℕ), (2 : ℕ) ^ (x8 x9 + (1 : ℕ))) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → x2 % (4 : ℕ) = (2 : ℕ) → ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ ∃ (x8 : Fin (6 : ℕ) → ℕ), x2 = x6 + x7 + ∑ x9 : Fin (6 : ℕ), (2 : ℕ) ^ (x8 x9 + (1 : ℕ))) := by
  obtain ⟨N₂, h₂⟩ := two
  obtain ⟨N₆, h₆⟩ := six
  refine ⟨max N₂ N₆, fun n hn he h4 => ?_⟩
  have hlt : n % (8 : ℕ) < 8 := Nat.mod_lt _ (by decide)
  have hpar : n % (2 : ℕ) = (0 : ℕ) := by
    have := (Nat.even_iff.mp he)
    omega
  by_cases hr : n % (8 : ℕ) = (2 : ℕ)
  · exact h₂ n ((le_max_left N₂ N₆).trans hn) he hr
  · have hr6 : n % (8 : ℕ) = (6 : ℕ) := by omega
    exact h₆ n ((le_max_right N₂ N₆).trans hn) he hr6

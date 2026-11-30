import Mathlib

-- child 1 zh: 模 4 余 2 的偶目标：存在起点，使每个不小于它的 4k+2 型偶数可表为两个素数与六个二的正整数次幂之和。
-- child 1 en: For the even targets congruent to 2 modulo 4: some origin works so every such even at or above it is a sum of two primes and six positive powers of two.
-- child 2 zh: 模 4 余 0 的偶目标：存在起点，使每个不小于它的 4k 型偶数可表为两个素数与六个二的正整数次幂之和。
-- child 2 en: For the even targets divisible by 4: some origin works so every such even at or above it is a sum of two primes and six positive powers of two.
theorem Conjectures.Cuts.Cut5b34d37235fe7901eb4eb4c2
    (two :
      ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → x2 % (4 : ℕ) = (2 : ℕ) →
        ∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧ ∃ (x7 : Fin (6 : ℕ) → ℕ), x2 = x5 + x6 + ∑ x8 : Fin (6 : ℕ), (2 : ℕ) ^ (x7 x8 + (1 : ℕ)))
    (zero :
      ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → x2 % (4 : ℕ) = (0 : ℕ) →
        ∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧ ∃ (x7 : Fin (6 : ℕ) → ℕ), x2 = x5 + x6 + ∑ x8 : Fin (6 : ℕ), (2 : ℕ) ^ (x7 x8 + (1 : ℕ))) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → ∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧ ∃ (x7 : Fin (6 : ℕ) → ℕ), x2 = x5 + x6 + ∑ x8 : Fin (6 : ℕ), (2 : ℕ) ^ (x7 x8 + (1 : ℕ))) := by
  obtain ⟨N₂, h₂⟩ := two
  obtain ⟨N₀, h₀⟩ := zero
  refine ⟨max N₂ N₀, fun n hn he => ?_⟩
  by_cases hr : n % (4 : ℕ) = (2 : ℕ)
  · exact h₂ n ((le_max_left N₂ N₀).trans hn) he hr
  · have hr0 : n % (4 : ℕ) = (0 : ℕ) := by
      have hlt : n % (4 : ℕ) < 4 := Nat.mod_lt _ (by decide)
      have hpar : n % (2 : ℕ) = (0 : ℕ) := by
        have := (Nat.even_iff.mp he)
        omega
      omega
    exact h₀ n ((le_max_right N₂ N₀).trans hn) he hr0

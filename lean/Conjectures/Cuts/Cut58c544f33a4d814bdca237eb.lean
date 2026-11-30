import Mathlib

-- child 1 zh: 模 32 余 2 的偶目标：存在起点，使每个不小于它的 32k+2 型偶数可表为两个素数与六个二的正整数次幂之和。
-- child 1 en: For the even targets congruent to 2 modulo 32: some origin works so every such even at or above it is a sum of two primes and six positive powers of two.
-- child 2 zh: 模 32 余 18 的偶目标：存在起点，使每个不小于它的 32k+18 型偶数可表为两个素数与六个二的正整数次幂之和。
-- child 2 en: For the even targets congruent to 18 modulo 32: some origin works so every such even at or above it is a sum of two primes and six positive powers of two.
theorem Conjectures.Cuts.Cut58c544f33a4d814bdca237eb
    (two :
      ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → x2 % (32 : ℕ) = (2 : ℕ) →
        ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ ∃ (x8 : Fin (6 : ℕ) → ℕ), x2 = x6 + x7 + ∑ x9 : Fin (6 : ℕ), (2 : ℕ) ^ (x8 x9 + (1 : ℕ)))
    (eighteen :
      ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → x2 % (32 : ℕ) = (18 : ℕ) →
        ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ ∃ (x8 : Fin (6 : ℕ) → ℕ), x2 = x6 + x7 + ∑ x9 : Fin (6 : ℕ), (2 : ℕ) ^ (x8 x9 + (1 : ℕ))) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → x2 % (16 : ℕ) = (2 : ℕ) → ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ ∃ (x8 : Fin (6 : ℕ) → ℕ), x2 = x6 + x7 + ∑ x9 : Fin (6 : ℕ), (2 : ℕ) ^ (x8 x9 + (1 : ℕ))) := by
  obtain ⟨N₂, h₂⟩ := two
  obtain ⟨N₁₈, h₁₈⟩ := eighteen
  refine ⟨max N₂ N₁₈, fun n hn he h16 => ?_⟩
  have hlt : n % (32 : ℕ) < 32 := Nat.mod_lt _ (by decide)
  by_cases hr : n % (32 : ℕ) = (2 : ℕ)
  · exact h₂ n ((le_max_left N₂ N₁₈).trans hn) he hr
  · have hr18 : n % (32 : ℕ) = (18 : ℕ) := by
      have hpar : n % (2 : ℕ) = (0 : ℕ) := by
        have := (Nat.even_iff.mp he)
        omega
      omega
    exact h₁₈ n ((le_max_right N₂ N₁₈).trans hn) he hr18

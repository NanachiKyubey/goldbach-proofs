import Mathlib

-- child 1 zh: 计数形式：GRH 下每个超过阈值的偶数，其十二幂分解的指数向量个数为正。
-- child 1 en: Counting form: under GRH every even integer past the threshold has a positive number of twelve-power exponent vectors.
-- child 2 zh: 抽取形式：指数向量计数为正即可取出两个素数与该指数向量。
-- child 2 en: Extraction: a positive count of exponent vectors yields the two primes and the vector.

theorem Conjectures.Cuts.Cutde45242ba7a32c62bb97cbc1
    (hCount : (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re →
        (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) →
      ∀ N : ℕ, (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N → Even N →
        0 < {a : Fin 12 → ℕ | ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
          N = p + q + ∑ i : Fin 12, 2 ^ (a i + 1)}.ncard)
    (hExtract : ∀ (N : ℕ), Even N →
        0 < {a : Fin 12 → ℕ | ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
          N = p + q + ∑ i : Fin 12, 2 ^ (a i + 1)}.ncard →
        ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 12 → ℕ,
          N = p + q + ∑ i : Fin 12, 2 ^ (a i + 1)) :
    ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re →
        (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) →
      ∀ N : ℕ, (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N → Even N →
        (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 12 → ℕ,
          N = p + q + ∑ i : Fin 12, 2 ^ (a i + 1))) := by
  intro grh N hN he
  exact hExtract N he (hCount grh N hN he)

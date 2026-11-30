import Mathlib

-- child 1 zh: 证明六二幂小和表示主命题，不要求两个素数有序。
-- child 1 en: Prove the six-power small-sum representation without ordering the two primes.
-- child 2 zh: 在保持二幂小和上界的同时交换两个素数，使第一个素数不大于第二个。
-- child 2 en: Swap the primes while preserving the power-sum bound and enforce the requested ordering.

theorem Conjectures.Cuts.Cut26b5969800f029ebac5dd97b
    (hMain : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 6 → ℕ,
        N = p + q + ∑ i : Fin 6, (2 : ℕ) ^ (a i + (1 : ℕ)) ∧
          ((∑ i : Fin 6, (2 : ℕ) ^ (a i + (1 : ℕ)) : ℕ) : ℝ) ≤ (N : ℝ) ^ ε)
    (hSwap : ∀ (N p q : ℕ) (B : ℝ), Nat.Prime p → Nat.Prime q → ∀ a : Fin 6 → ℕ,
      N = p + q + ∑ i : Fin 6, (2 : ℕ) ^ (a i + (1 : ℕ)) →
        ((∑ i : Fin 6, (2 : ℕ) ^ (a i + (1 : ℕ)) : ℕ) : ℝ) ≤ B →
          ∃ p' q' : ℕ, Nat.Prime p' ∧ Nat.Prime q' ∧ ∃ a' : Fin 6 → ℕ,
            N = p' + q' + ∑ i : Fin 6, (2 : ℕ) ^ (a' i + (1 : ℕ)) ∧
              ((∑ i : Fin 6, (2 : ℕ) ^ (a' i + (1 : ℕ)) : ℕ) : ℝ) ≤ B ∧ p' ≤ q') :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → x1 ≤ (1 : ℝ) → ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → Even x5 → ∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ Nat.Prime x9 ∧ ∃ (x10 : Fin (6 : ℕ) → ℕ), x5 = x8 + x9 + ∑ x11 : Fin (6 : ℕ), (2 : ℕ) ^ (x10 x11 + (1 : ℕ)) ∧ (↑(∑ x11 : Fin (6 : ℕ), (2 : ℕ) ^ (x10 x11 + (1 : ℕ))) : ℝ) ≤ (↑x5 : ℝ) ^ x1 ∧ x8 ≤ x9) := by
  intro ε hε hε1
  obtain ⟨N₀, h⟩ := hMain ε hε hε1
  refine ⟨N₀, fun N hN hEven => ?_⟩
  obtain ⟨p, q, hp, hq, a, heq, hbound⟩ := h N hN hEven
  exact hSwap N p q ((N : ℝ) ^ ε) hp hq a heq hbound

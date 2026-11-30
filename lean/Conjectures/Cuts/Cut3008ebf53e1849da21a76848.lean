import Mathlib

-- child 1 zh: 模四余零的偶数目标可由两个素数加六个二的幂表示，且幂和不超过 N 的任意正幂。
-- child 1 en: Even targets congruent to zero modulo four have a two-prime plus six-power-of-two representation with power sum below every positive power of N.
-- child 2 zh: 模四余二的偶数目标有同样的表示。
-- child 2 en: Even targets congruent to two modulo four have the same representation.

theorem Conjectures.Cuts.Cut3008ebf53e1849da21a76848
    (h0 : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → (∃ k : ℕ, N = 4 * k) → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 6 → ℕ, N = p + q + ∑ i : Fin 6, 2 ^ (a i + 1) ∧ ((∑ i : Fin 6, (2 : ℕ) ^ (a i + 1) : ℕ) : ℝ) ≤ (N : ℝ) ^ ε)
    (h2 : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → (∃ k : ℕ, N = 4 * k + 2) → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 6 → ℕ, N = p + q + ∑ i : Fin 6, 2 ^ (a i + 1) ∧ ((∑ i : Fin 6, (2 : ℕ) ^ (a i + 1) : ℕ) : ℝ) ≤ (N : ℝ) ^ ε) :
    (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 6 → ℕ, N = p + q + ∑ i : Fin 6, 2 ^ (a i + 1) ∧ ((∑ i : Fin 6, (2 : ℕ) ^ (a i + 1) : ℕ) : ℝ) ≤ (N : ℝ) ^ ε) := by
  intro eps heps
  obtain ⟨N0, h0'⟩ := h0 eps heps
  obtain ⟨N2, h2'⟩ := h2 eps heps
  refine ⟨max N0 N2, ?_⟩
  intro N hN hev
  have hN0 : N0 ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : N2 ≤ N := le_trans (le_max_right _ _) hN
  obtain ⟨m, hm⟩ := hev
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact h0' N hN0 ⟨m, hm⟩ ⟨k, by omega⟩
  · exact h2' N hN2 ⟨m, hm⟩ ⟨k, by omega⟩

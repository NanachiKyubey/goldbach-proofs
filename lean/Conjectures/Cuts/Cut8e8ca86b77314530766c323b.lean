import Mathlib

-- child 1 zh: 模四余零的偶数目标可由两个素数加五个二的幂表示。
-- child 1 en: Even targets congruent to zero modulo four are a sum of two primes and five powers of two.
-- child 2 zh: 模四余二的偶数目标有同样的表示。
-- child 2 en: Even targets congruent to two modulo four have the same representation.

theorem Conjectures.Cuts.Cut8e8ca86b77314530766c323b
    (h0 : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → (∃ k : ℕ, x2 = 4 * k) → ∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧ ∃ (x7 : Fin (5 : ℕ) → ℕ), x2 = x5 + x6 + ∑ x8 : Fin (5 : ℕ), (2 : ℕ) ^ (x7 x8 + (1 : ℕ)))
    (h2 : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → (∃ k : ℕ, x2 = 4 * k + 2) → ∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧ ∃ (x7 : Fin (5 : ℕ) → ℕ), x2 = x5 + x6 + ∑ x8 : Fin (5 : ℕ), (2 : ℕ) ^ (x7 x8 + (1 : ℕ))) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → ∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧ ∃ (x7 : Fin (5 : ℕ) → ℕ), x2 = x5 + x6 + ∑ x8 : Fin (5 : ℕ), (2 : ℕ) ^ (x7 x8 + (1 : ℕ))) := by
  obtain ⟨X0, h0'⟩ := h0
  obtain ⟨X2, h2'⟩ := h2
  refine ⟨max X0 X2, ?_⟩
  intro x2 hx hev
  have hX0 : X0 ≤ x2 := le_trans (le_max_left _ _) hx
  have hX2 : X2 ≤ x2 := le_trans (le_max_right _ _) hx
  obtain ⟨m, hm⟩ := hev
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact h0' x2 hX0 ⟨m, hm⟩ ⟨k, by omega⟩
  · exact h2' x2 hX2 ⟨m, hm⟩ ⟨k, by omega⟩

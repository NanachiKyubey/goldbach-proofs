import Mathlib

-- child 1 zh: 模四余零的偶数目标在中心窗内有误差不超过二的素数对。
-- child 1 en: Even targets congruent to zero modulo four have a prime pair in the central window with error at most two.
-- child 2 zh: 模四余二的偶数目标同样有该素数对。
-- child 2 en: Even targets congruent to two modulo four have the same prime pair.

theorem Conjectures.Cuts.Cut84cb54f9a6e3f4acae6e76fe
    (h0 : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → Even n → (∃ k : ℕ, n = 4 * k) → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3*p ≤ 2*n ∧ 2*n ≤ 6*p ∧ |(p:ℤ)+(q:ℤ)-(n:ℤ)| ≤ 2)
    (h2 : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → Even n → (∃ k : ℕ, n = 4 * k + 2) → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3*p ≤ 2*n ∧ 2*n ≤ 6*p ∧ |(p:ℤ)+(q:ℤ)-(n:ℤ)| ≤ 2) :
    (∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3*p ≤ 2*n ∧ 2*n ≤ 6*p ∧ |(p:ℤ)+(q:ℤ)-(n:ℤ)| ≤ 2) := by
  obtain ⟨N0, h0'⟩ := h0
  obtain ⟨N2, h2'⟩ := h2
  refine ⟨max N0 N2, ?_⟩
  intro n hn hev
  have hn0 : N0 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N2 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨m, hm⟩ := hev
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact h0' n hn0 ⟨m, hm⟩ ⟨k, by omega⟩
  · exact h2' n hn2 ⟨m, hm⟩ ⟨k, by omega⟩

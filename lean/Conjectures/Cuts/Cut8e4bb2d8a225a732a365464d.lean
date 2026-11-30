import Mathlib

-- child 1 zh: 模四余零的偶数目标带一个不超过平方根的二次幂移位，可写成两个素数之和再加该移位。
-- child 1 en: Even targets congruent to zero modulo four carry a power-of-two shift below the square root with a two-prime representation.
-- child 2 zh: 模四余二的偶数目标具有同样的移位表示。
-- child 2 en: Even targets congruent to two modulo four carry the same shift representation.

theorem Conjectures.Cuts.Cut8e4bb2d8a225a732a365464d
    (h0 : ∃ N : ℕ, ∀ n ≥ N, Even n → (∃ k : ℕ, n = 4 * k) → ∃ e p q : ℕ, 1 ≤ e ∧ (2^e)^2 ≤ n ∧ Nat.Prime p ∧ Nat.Prime q ∧ n = p+q+2^e ∧ p+q ≤ 3*p ∧ 3*p ≤ 2*(p+q))
    (h2 : ∃ N : ℕ, ∀ n ≥ N, Even n → (∃ k : ℕ, n = 4 * k + 2) → ∃ e p q : ℕ, 1 ≤ e ∧ (2^e)^2 ≤ n ∧ Nat.Prime p ∧ Nat.Prime q ∧ n = p+q+2^e ∧ p+q ≤ 3*p ∧ 3*p ≤ 2*(p+q)) :
    (∃ N : ℕ, ∀ n ≥ N, Even n → ∃ e p q : ℕ, 1 ≤ e ∧ (2^e)^2 ≤ n ∧ Nat.Prime p ∧ Nat.Prime q ∧ n = p+q+2^e ∧ p+q ≤ 3*p ∧ 3*p ≤ 2*(p+q)) := by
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

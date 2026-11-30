import Mathlib

-- child 1 zh: 每个充分大偶数都是两个素数、六个正指数二幂之和（Linnik 六幂输入）。
-- child 1 en: Every sufficiently large even integer is a sum of two primes and six positive powers of two.
-- child 2 zh: 在充分大的偶数上，任何六幂表示都可以压缩成五幂表示（截断压缩步骤）。
-- child 2 en: Above a threshold, any six-power representation compresses to a five-power representation.

theorem Conjectures.Cuts.Cut503b26ed24b5a7c1b9c21879 (h₁ : ∃ (N1 : ℕ), ∀ (N : ℕ), N1 ≤ N → Even N → ∃ (p q : ℕ), Nat.Prime p ∧ Nat.Prime q ∧ ∃ (a : Fin (6 : ℕ) → ℕ), N = p + q + ∑ i : Fin (6 : ℕ), (2 : ℕ) ^ (a i + (1 : ℕ))) (h₂ : ∃ (N2 : ℕ), ∀ (N : ℕ), N2 ≤ N → Even N → (∃ (p q : ℕ), Nat.Prime p ∧ Nat.Prime q ∧ ∃ (a : Fin (6 : ℕ) → ℕ), N = p + q + ∑ i : Fin (6 : ℕ), (2 : ℕ) ^ (a i + (1 : ℕ))) → (∃ (p q : ℕ), Nat.Prime p ∧ Nat.Prime q ∧ ∃ (a : Fin (5 : ℕ) → ℕ), N = p + q + ∑ i : Fin (5 : ℕ), (2 : ℕ) ^ (a i + (1 : ℕ)))) : (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → ∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧ ∃ (x7 : Fin (5 : ℕ) → ℕ), x2 = x5 + x6 + ∑ x8 : Fin (5 : ℕ), (2 : ℕ) ^ (x7 x8 + (1 : ℕ))) := by
  obtain ⟨N1, h1⟩ := h₁
  obtain ⟨N2, h2⟩ := h₂
  refine ⟨max N1 N2, ?_⟩
  intro x2 hx hEven
  have hx1 : N1 ≤ x2 := le_trans (le_max_left N1 N2) hx
  have hx2 : N2 ≤ x2 := le_trans (le_max_right N1 N2) hx
  exact h2 x2 hx2 hEven (h1 x2 hx1 hEven)

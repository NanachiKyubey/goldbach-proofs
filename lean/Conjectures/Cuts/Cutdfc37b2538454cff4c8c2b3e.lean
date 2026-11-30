import Mathlib

-- child 1 zh: 偶数指数时，二倍六次幂可写成两个素数之和。
-- child 1 en: For even exponents twice a sixth power is a sum of two primes.
-- child 2 zh: 奇数指数时同样成立。
-- child 2 en: For odd exponents the same representation holds.

theorem Conjectures.Cuts.Cutdfc37b2538454cff4c8c2b3e
    (h0 : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (Even x2) → ∃ (x4 : ℕ) (x5 : ℕ), Nat.Prime x4 ∧ Nat.Prime x5 ∧ x4 + x5 = (2 : ℕ) * x2 ^ (6 : ℕ) ∧ x4 ≤ x5)
    (h2 : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (Odd x2) → ∃ (x4 : ℕ) (x5 : ℕ), Nat.Prime x4 ∧ Nat.Prime x5 ∧ x4 + x5 = (2 : ℕ) * x2 ^ (6 : ℕ) ∧ x4 ≤ x5) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → ∃ (x4 : ℕ) (x5 : ℕ), Nat.Prime x4 ∧ Nat.Prime x5 ∧ x4 + x5 = (2 : ℕ) * x2 ^ (6 : ℕ) ∧ x4 ≤ x5) := by
  obtain ⟨X0, h0'⟩ := h0
  obtain ⟨X2, h2'⟩ := h2
  refine ⟨max X0 X2, ?_⟩
  intro x2 hx
  have hX0 : X0 ≤ x2 := le_trans (le_max_left _ _) hx
  have hX2 : X2 ≤ x2 := le_trans (le_max_right _ _) hx
  rcases Nat.even_or_odd x2 with hev | hodd
  · exact h0' x2 hX0 hev
  · exact h2' x2 hX2 hodd

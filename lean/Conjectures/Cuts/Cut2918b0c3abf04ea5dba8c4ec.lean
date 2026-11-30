import Mathlib

-- child 1 zh: 无序版本：存在阈值，使每个不小于阈值的偶数都可表为两个素数与六个二的正整数次幂之和。
-- child 1 en: Unordered version: some threshold works so every even at or above it is a sum of two primes and six positive powers of two.
-- child 2 zh: 两个加数在六幂之和前的次序可以互换：对任意两自然数与任意六元指数向量，交换两加数不改变总和。
-- child 2 en: The two summands may be interchanged ahead of the six-power block: swapping them leaves the total unchanged for every pair of naturals and every six-tuple of exponents.
theorem Conjectures.Cuts.Cut2918b0c3abf04ea5dba8c4ec
    (unordered :
      ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → ∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧ ∃ (x7 : Fin (6 : ℕ) → ℕ), x2 = x5 + x6 + ∑ x8 : Fin (6 : ℕ), (2 : ℕ) ^ (x7 x8 + (1 : ℕ)))
    (commute :
      ∀ (x5 x6 : ℕ) (x7 : Fin (6 : ℕ) → ℕ),
        x5 + x6 + ∑ x8 : Fin (6 : ℕ), (2 : ℕ) ^ (x7 x8 + (1 : ℕ))
          = x6 + x5 + ∑ x8 : Fin (6 : ℕ), (2 : ℕ) ^ (x7 x8 + (1 : ℕ))) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → ∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧ ∃ (x7 : Fin (6 : ℕ) → ℕ), x2 = x5 + x6 + ∑ x8 : Fin (6 : ℕ), (2 : ℕ) ^ (x7 x8 + (1 : ℕ)) ∧ x6 ≤ x5) := by
  obtain ⟨N, hN⟩ := unordered
  refine ⟨N, fun n hn he => ?_⟩
  obtain ⟨a, b, ha, hb, pw, hsum⟩ := hN n hn he
  by_cases h : a ≤ b
  · exact ⟨b, a, hb, ha, pw, hsum.trans (commute a b pw), h⟩
  · exact ⟨a, b, ha, hb, pw, hsum, Nat.le_of_lt (Nat.lt_of_not_ge h)⟩

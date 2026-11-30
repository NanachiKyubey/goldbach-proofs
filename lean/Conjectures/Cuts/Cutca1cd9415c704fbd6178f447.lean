import Mathlib

-- child 1 zh: 无序版本：存在起点，使每个不小于它的偶数都可表为两个素数与五个二的正整数次幂之和。
-- child 1 en: Unordered version: some origin works so every even at or above it is a sum of two primes and five positive powers of two.
-- child 2 zh: 两个加数在五幂之和前的次序可以互换：对任意两自然数与任意五元指数向量，交换两加数不改变总和。
-- child 2 en: The two summands may be interchanged ahead of the five-power block: swapping them leaves the total unchanged for every pair of naturals and every five-tuple of exponents.
theorem Conjectures.Cuts.Cutca1cd9415c704fbd6178f447
    (unordered :
      ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → ∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧ ∃ (x7 : Fin (5 : ℕ) → ℕ), x2 = x5 + x6 + ∑ x8 : Fin (5 : ℕ), (2 : ℕ) ^ (x7 x8 + (1 : ℕ)))
    (commute :
      ∀ (x5 x6 : ℕ) (x7 : Fin (5 : ℕ) → ℕ),
        x5 + x6 + ∑ x8 : Fin (5 : ℕ), (2 : ℕ) ^ (x7 x8 + (1 : ℕ))
          = x6 + x5 + ∑ x8 : Fin (5 : ℕ), (2 : ℕ) ^ (x7 x8 + (1 : ℕ))) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → ∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧ ∃ (x7 : Fin (5 : ℕ) → ℕ), x2 = x5 + x6 + ∑ x8 : Fin (5 : ℕ), (2 : ℕ) ^ (x7 x8 + (1 : ℕ)) ∧ x5 ≤ x6) := by
  obtain ⟨N, hN⟩ := unordered
  refine ⟨N, fun n hn he => ?_⟩
  obtain ⟨a, b, ha, hb, pw, hsum⟩ := hN n hn he
  by_cases h : a ≤ b
  · exact ⟨a, b, ha, hb, pw, hsum, h⟩
  · exact ⟨b, a, hb, ha, pw, hsum.trans (commute a b pw), le_of_not_ge h⟩

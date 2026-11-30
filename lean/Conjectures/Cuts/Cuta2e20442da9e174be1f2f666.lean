import Mathlib

-- child 1 zh: 无序版本：对 (0,1] 内每个指数，存在阈值使每个不小于阈值的偶数都可表为两个素数与六个二的正整数次幂之和，且幂和不超过目标的该指数次幂。
-- child 1 en: Unordered version: for every exponent in (0,1], some threshold works so every even at or above it is a sum of two primes and six positive powers of two with power sum at most the target to that exponent.
-- child 2 zh: 两个加数在六幂之和前的次序可以互换：对任意两自然数与任意六元指数向量，交换两加数不改变总和。
-- child 2 en: The two summands may be interchanged ahead of the six-power block: swapping them leaves the total unchanged for every pair of naturals and every six-tuple of exponents.
theorem Conjectures.Cuts.Cuta2e20442da9e174be1f2f666
    (unordered :
      ∀ (x1 : ℝ), (0 : ℝ) < x1 → x1 ≤ (1 : ℝ) → ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → Even x5 → ∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ Nat.Prime x9 ∧ ∃ (x10 : Fin (6 : ℕ) → ℕ), x5 = x8 + x9 + ∑ x11 : Fin (6 : ℕ), (2 : ℕ) ^ (x10 x11 + (1 : ℕ)) ∧ (↑(∑ x11 : Fin (6 : ℕ), (2 : ℕ) ^ (x10 x11 + (1 : ℕ))) : ℝ) ≤ (↑x5 : ℝ) ^ x1)
    (commute :
      ∀ (x8 x9 : ℕ) (x10 : Fin (6 : ℕ) → ℕ),
        x8 + x9 + ∑ x11 : Fin (6 : ℕ), (2 : ℕ) ^ (x10 x11 + (1 : ℕ))
          = x9 + x8 + ∑ x11 : Fin (6 : ℕ), (2 : ℕ) ^ (x10 x11 + (1 : ℕ))) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → x1 ≤ (1 : ℝ) → ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → Even x5 → ∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ Nat.Prime x9 ∧ ∃ (x10 : Fin (6 : ℕ) → ℕ), x5 = x8 + x9 + ∑ x11 : Fin (6 : ℕ), (2 : ℕ) ^ (x10 x11 + (1 : ℕ)) ∧ (↑(∑ x11 : Fin (6 : ℕ), (2 : ℕ) ^ (x10 x11 + (1 : ℕ))) : ℝ) ≤ (↑x5 : ℝ) ^ x1 ∧ x8 ≤ x9) := by
  intro e he0 he1
  obtain ⟨N, hN⟩ := unordered e he0 he1
  refine ⟨N, fun n hn he => ?_⟩
  obtain ⟨a, b, ha, hb, pw, hsum, hpow⟩ := hN n hn he
  by_cases h : a ≤ b
  · exact ⟨a, b, ha, hb, pw, hsum, hpow, h⟩
  · exact ⟨b, a, hb, ha, pw, hsum.trans (commute a b pw), hpow, le_of_not_ge h⟩

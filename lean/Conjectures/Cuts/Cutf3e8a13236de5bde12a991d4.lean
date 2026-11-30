import Mathlib

-- child 1 zh: 有限初始段：对 20 到 1000000 之间的每个 x1，存在更大的 x3 和素因子 x4，使 x4 整除 x3 平方加一，且 x3 的 1323 次方小于 x4 的 1000 次方。
-- child 1 en: Finite initial segment: for every x1 between 20 and 1000000 there are x3 larger than x1 and a prime x4 dividing x3 squared plus one with x3 to the 1323rd power below x4 to the 1000th power.
-- child 2 zh: 尾部：对大于 1000000 的每个 x1，存在更大的 x3 和素因子 x4，使 x4 整除 x3 平方加一，且 x3 的 1323 次方小于 x4 的 1000 次方。
-- child 2 en: Tail: for every x1 above 1000000 there are x3 larger than x1 and a prime x4 dividing x3 squared plus one with x3 to the 1323rd power below x4 to the 1000th power.

theorem Conjectures.Cuts.Cutf3e8a13236de5bde12a991d4
  (h₁ : ∀ (x1 : ℕ), (20 : ℕ) < x1 → x1 ≤ (1000000 : ℕ) → ∃ (x3 : ℕ) (x4 : ℕ), x1 < x3 ∧ Nat.Prime x4 ∧ x4 ∣ x3 ^ (2 : ℕ) + (1 : ℕ) ∧ x3 ^ (1323 : ℕ) < x4 ^ (1000 : ℕ))
  (h₂ : ∀ (x1 : ℕ), (1000000 : ℕ) < x1 → ∃ (x3 : ℕ) (x4 : ℕ), x1 < x3 ∧ Nat.Prime x4 ∧ x4 ∣ x3 ^ (2 : ℕ) + (1 : ℕ) ∧ x3 ^ (1323 : ℕ) < x4 ^ (1000 : ℕ))
  : (∀ (x1 : ℕ), (20 : ℕ) < x1 → ∃ (x3 : ℕ) (x4 : ℕ), x1 < x3 ∧ Nat.Prime x4 ∧ x4 ∣ x3 ^ (2 : ℕ) + (1 : ℕ) ∧ x3 ^ (1323 : ℕ) < x4 ^ (1000 : ℕ)) := by
  intro x1 h1
  by_cases hc : x1 ≤ 1000000
  · exact h₁ x1 h1 hc
  · exact h₂ x1 (not_le.mp hc)

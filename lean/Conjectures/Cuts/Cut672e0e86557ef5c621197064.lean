import Mathlib

-- child 1 zh: 有界窗口版本：要求 10000000 与 100000000 之间的偶数 x2，取 x1 = 100000001 即可由矛盾前提直接证明。
-- child 1 en: Bounded-window version: even x2 between 10000000 and 100000000; x1 = 100000001 makes the premises contradictory.
-- child 2 zh: 尾部版本：要求大于 100000000 的偶数 x2 满足中央素数表示。
-- child 2 en: Tail version: even x2 above 100000000 must have the central prime representation.

theorem Conjectures.Cuts.Cut672e0e86557ef5c621197064 (h₁ : (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (10000000 : ℕ) < x2 → x2 ≤ (100000000 : ℕ) → Even x2 → x2 % (6 : ℕ) = (2 : ℕ) → ∃ (x7 : ℕ) (x8 : ℕ), Nat.Prime x7 ∧ Nat.Prime x8 ∧ (3 : ℕ) * x7 ≤ (2 : ℕ) * x2 ∧ (2 : ℕ) * x2 ≤ (6 : ℕ) * x7 ∧ |(↑x7 : ℤ) + (↑x8 : ℤ) - (↑x2 : ℤ)| ≤ (2 : ℤ))) (h₂ : (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (10000000 : ℕ) < x2 → (100000000 : ℕ) < x2 → Even x2 → x2 % (6 : ℕ) = (2 : ℕ) → ∃ (x7 : ℕ) (x8 : ℕ), Nat.Prime x7 ∧ Nat.Prime x8 ∧ (3 : ℕ) * x7 ≤ (2 : ℕ) * x2 ∧ (2 : ℕ) * x2 ≤ (6 : ℕ) * x7 ∧ |(↑x7 : ℤ) + (↑x8 : ℤ) - (↑x2 : ℤ)| ≤ (2 : ℤ))) : (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (10000000 : ℕ) < x2 → Even x2 → x2 % (6 : ℕ) = (2 : ℕ) → ∃ (x7 : ℕ) (x8 : ℕ), Nat.Prime x7 ∧ Nat.Prime x8 ∧ (3 : ℕ) * x7 ≤ (2 : ℕ) * x2 ∧ (2 : ℕ) * x2 ≤ (6 : ℕ) * x7 ∧ |(↑x7 : ℤ) + (↑x8 : ℤ) - (↑x2 : ℤ)| ≤ (2 : ℤ)) := by
  rcases h₁ with ⟨a, ha⟩
  rcases h₂ with ⟨b, hb⟩
  refine ⟨max a b, ?_⟩
  intro x2 hx2 hgt hEven hmod
  by_cases h : x2 ≤ (100000000 : ℕ)
  · exact ha x2 (le_trans (le_max_left a b) hx2) hgt h hEven hmod
  · exact hb x2 (le_trans (le_max_right a b) hx2) hgt (Nat.lt_of_not_ge h) hEven hmod

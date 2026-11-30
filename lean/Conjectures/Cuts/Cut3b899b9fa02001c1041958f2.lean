import Mathlib

-- child 1 zh: 有界窗口版本：仅要求 10000000 以内的偶数 x2，取 x1 = 10000001 即可由矛盾前提直接证明。
-- child 1 en: Bounded-window version: only even x2 up to 10000000 are required, so x1 = 10000001 makes the premises contradictory.
-- child 2 zh: 尾部版本：要求大于 10000000 的偶数 x2 满足中央素数表示。
-- child 2 en: Tail version: even x2 above 10000000 must have the central prime representation.

theorem Conjectures.Cuts.Cut3b899b9fa02001c1041958f2 (h₁ : (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 ≤ (10000000 : ℕ) → Even x2 → x2 % (6 : ℕ) = (2 : ℕ) → ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ (3 : ℕ) * x6 ≤ (2 : ℕ) * x2 ∧ (2 : ℕ) * x2 ≤ (6 : ℕ) * x6 ∧ |(↑x6 : ℤ) + (↑x7 : ℤ) - (↑x2 : ℤ)| ≤ (2 : ℤ))) (h₂ : (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (10000000 : ℕ) < x2 → Even x2 → x2 % (6 : ℕ) = (2 : ℕ) → ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ (3 : ℕ) * x6 ≤ (2 : ℕ) * x2 ∧ (2 : ℕ) * x2 ≤ (6 : ℕ) * x6 ∧ |(↑x6 : ℤ) + (↑x7 : ℤ) - (↑x2 : ℤ)| ≤ (2 : ℤ))) : (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → x2 % (6 : ℕ) = (2 : ℕ) → ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ (3 : ℕ) * x6 ≤ (2 : ℕ) * x2 ∧ (2 : ℕ) * x2 ≤ (6 : ℕ) * x6 ∧ |(↑x6 : ℤ) + (↑x7 : ℤ) - (↑x2 : ℤ)| ≤ (2 : ℤ)) := by
  rcases h₁ with ⟨a, ha⟩
  rcases h₂ with ⟨b, hb⟩
  refine ⟨max a b, ?_⟩
  intro x2 hx2 hEven hmod
  by_cases h : x2 ≤ (10000000 : ℕ)
  · exact ha x2 (le_trans (le_max_left a b) hx2) h hEven hmod
  · exact hb x2 (le_trans (le_max_right a b) hx2) (Nat.lt_of_not_ge h) hEven hmod

import Mathlib

-- child 1 zh: 目标不超过一百万时，窗口内存在所需素数。
-- child 1 en: Up to one million the required prime in the window exists.
-- child 2 zh: 目标超过一百万时同样存在。
-- child 2 en: Beyond one million it exists as well.

theorem Conjectures.Cuts.Cutb21c4770ca78bb29d4bbbe44
    (h0 : ∀ (x1 : ℕ), Even x1 → (x1 ≤ 1000000) → (24 : ℕ) ≤ x1 → ∃ x4 ≤ x1, Nat.Prime x4 ∧ (Nat.Prime (x1 - (10 : ℕ) - x4) ∨ Nat.Prime (x1 - (20 : ℕ) - x4)))
    (h2 : ∀ (x1 : ℕ), Even x1 → (1000000 < x1) → (24 : ℕ) ≤ x1 → ∃ x4 ≤ x1, Nat.Prime x4 ∧ (Nat.Prime (x1 - (10 : ℕ) - x4) ∨ Nat.Prime (x1 - (20 : ℕ) - x4))) :
    (∀ (x1 : ℕ), Even x1 → (24 : ℕ) ≤ x1 → ∃ x4 ≤ x1, Nat.Prime x4 ∧ (Nat.Prime (x1 - (10 : ℕ) - x4) ∨ Nat.Prime (x1 - (20 : ℕ) - x4))) := by
  intro x1 hev h24
  by_cases h : x1 ≤ 1000000
  · exact h0 x1 hev h h24
  · exact h2 x1 hev (lt_of_not_ge h) h24

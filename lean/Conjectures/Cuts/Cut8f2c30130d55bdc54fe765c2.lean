import Mathlib

-- child 1 zh: 目标不超过一百万时，模十六非六类的目标有六幂表示。
-- child 1 en: Up to one million the class six modulo eight but not modulo sixteen targets have the six-power representation.
-- child 2 zh: 目标超过一百万时同样成立。
-- child 2 en: Beyond one million the same holds.

theorem Conjectures.Cuts.Cut8f2c30130d55bdc54fe765c2
    (h0 : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → (x2 ≤ 1000000) → x2 % (8 : ℕ) = (6 : ℕ) → x2 % (16 : ℕ) ≠ (6 : ℕ) → ∃ (x7 : ℕ) (x8 : ℕ), Nat.Prime x7 ∧ Nat.Prime x8 ∧ ∃ (x9 : Fin (6 : ℕ) → ℕ), x2 = x7 + x8 + ∑ x10 : Fin (6 : ℕ), (2 : ℕ) ^ (x9 x10 + (1 : ℕ)))
    (h2 : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → (1000000 < x2) → x2 % (8 : ℕ) = (6 : ℕ) → x2 % (16 : ℕ) ≠ (6 : ℕ) → ∃ (x7 : ℕ) (x8 : ℕ), Nat.Prime x7 ∧ Nat.Prime x8 ∧ ∃ (x9 : Fin (6 : ℕ) → ℕ), x2 = x7 + x8 + ∑ x10 : Fin (6 : ℕ), (2 : ℕ) ^ (x9 x10 + (1 : ℕ))) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → x2 % (8 : ℕ) = (6 : ℕ) → x2 % (16 : ℕ) ≠ (6 : ℕ) → ∃ (x7 : ℕ) (x8 : ℕ), Nat.Prime x7 ∧ Nat.Prime x8 ∧ ∃ (x9 : Fin (6 : ℕ) → ℕ), x2 = x7 + x8 + ∑ x10 : Fin (6 : ℕ), (2 : ℕ) ^ (x9 x10 + (1 : ℕ))) := by
  obtain ⟨X0, h0'⟩ := h0
  obtain ⟨X2, h2'⟩ := h2
  refine ⟨max X0 X2, ?_⟩
  intro x2 hx hev h8 h16
  have hx0 : X0 ≤ x2 := le_trans (le_max_left _ _) hx
  have hx2 : X2 ≤ x2 := le_trans (le_max_right _ _) hx
  by_cases h : x2 ≤ 1000000
  · exact h0' x2 hx0 hev h h8 h16
  · exact h2' x2 hx2 hev (lt_of_not_ge h) h8 h16

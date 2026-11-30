import Mathlib

-- child 1 zh: 目标不超过一百万时，模四余二的偶数有五幂表示。
-- child 1 en: Up to one million the class two modulo four targets have the five-power representation.
-- child 2 zh: 目标超过一百万时同样成立。
-- child 2 en: Beyond one million the same holds.

theorem Conjectures.Cuts.Cutc1748c8e6a41d38cdae6434b
    (h0 : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → (x2 ≤ 1000000) → (∃ (x5 : ℕ), x2 = (4 : ℕ) * x5 + (2 : ℕ)) → ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ ∃ (x8 : Fin (5 : ℕ) → ℕ), x2 = x6 + x7 + ∑ x9 : Fin (5 : ℕ), (2 : ℕ) ^ (x8 x9 + (1 : ℕ)))
    (h2 : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → (1000000 < x2) → (∃ (x5 : ℕ), x2 = (4 : ℕ) * x5 + (2 : ℕ)) → ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ ∃ (x8 : Fin (5 : ℕ) → ℕ), x2 = x6 + x7 + ∑ x9 : Fin (5 : ℕ), (2 : ℕ) ^ (x8 x9 + (1 : ℕ))) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → (∃ (x5 : ℕ), x2 = (4 : ℕ) * x5 + (2 : ℕ)) → ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ ∃ (x8 : Fin (5 : ℕ) → ℕ), x2 = x6 + x7 + ∑ x9 : Fin (5 : ℕ), (2 : ℕ) ^ (x8 x9 + (1 : ℕ))) := by
  obtain ⟨X0, h0'⟩ := h0
  obtain ⟨X2, h2'⟩ := h2
  refine ⟨max X0 X2, ?_⟩
  intro x2 hx hev hclass
  have hx0 : X0 ≤ x2 := le_trans (le_max_left _ _) hx
  have hx2 : X2 ≤ x2 := le_trans (le_max_right _ _) hx
  by_cases h : x2 ≤ 1000000
  · exact h0' x2 hx0 hev h hclass
  · exact h2' x2 hx2 hev (lt_of_not_ge h) hclass

import Mathlib

-- child 1 zh: 模 16 余 2 的那一半剩余类上，六幂表示成立。
-- child 1 en: On the half of the residue class with x ≡ 2 (mod 16), the six-power representation holds.
-- child 2 zh: 模 16 余 10 的那一半剩余类上，同一表示结论成立。
-- child 2 en: On the other half, x ≢ 2 (mod 16), the same representation conclusion holds.
theorem Conjectures.Cuts.Cut497bf6b965af48ba2bd79c5a
    (h₁ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → x2 % (8 : ℕ) = (2 : ℕ) → x2 % (16 : ℕ) = (2 : ℕ) → ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ ∃ (x8 : Fin (6 : ℕ) → ℕ), x2 = x6 + x7 + ∑ x9 : Fin (6 : ℕ), (2 : ℕ) ^ (x8 x9 + (1 : ℕ)))
    (h₂ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → x2 % (8 : ℕ) = (2 : ℕ) → x2 % (16 : ℕ) ≠ (2 : ℕ) → ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ ∃ (x8 : Fin (6 : ℕ) → ℕ), x2 = x6 + x7 + ∑ x9 : Fin (6 : ℕ), (2 : ℕ) ^ (x8 x9 + (1 : ℕ)))
    : (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → x2 % (8 : ℕ) = (2 : ℕ) → ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ ∃ (x8 : Fin (6 : ℕ) → ℕ), x2 = x6 + x7 + ∑ x9 : Fin (6 : ℕ), (2 : ℕ) ^ (x8 x9 + (1 : ℕ))) := by
  obtain ⟨N₁, h₁⟩ := h₁
  obtain ⟨N₂, h₂⟩ := h₂
  refine ⟨max N₁ N₂, ?_⟩
  intro x2 hx heven h8
  by_cases h16 : x2 % (16 : ℕ) = (2 : ℕ)
  · exact h₁ x2 (le_trans (le_max_left _ _) hx) heven h8 h16
  · exact h₂ x2 (le_trans (le_max_right _ _) hx) heven h8 h16

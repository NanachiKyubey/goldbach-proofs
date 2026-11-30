import Mathlib

-- child 1 zh: 模 24 余 4 的子层上，Chen 型表示结论成立。
-- child 1 en: On the sub-class n ≡ 4 (mod 24) the Chen-type representation holds.
-- child 2 zh: 模 24 不余 4 的子层上，同一结论成立。
-- child 2 en: On the complementary sub-class the same conclusion holds.
theorem Conjectures.Cuts.Cuta7e10085727d1c56a58d24e1
    (h₁ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → x2 % (6 : ℕ) = (4 : ℕ) → x2 % (24 : ℕ) = (4 : ℕ) → ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ (3 : ℕ) * x6 ≤ (2 : ℕ) * x2 ∧ (2 : ℕ) * x2 ≤ (6 : ℕ) * x6 ∧ |(↑x6 : ℤ) + (↑x7 : ℤ) - (↑x2 : ℤ)| ≤ (2 : ℤ))
    (h₂ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → x2 % (6 : ℕ) = (4 : ℕ) → ¬ x2 % (24 : ℕ) = (4 : ℕ) → ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ (3 : ℕ) * x6 ≤ (2 : ℕ) * x2 ∧ (2 : ℕ) * x2 ≤ (6 : ℕ) * x6 ∧ |(↑x6 : ℤ) + (↑x7 : ℤ) - (↑x2 : ℤ)| ≤ (2 : ℤ))
    : (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → x2 % (6 : ℕ) = (4 : ℕ) → ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ (3 : ℕ) * x6 ≤ (2 : ℕ) * x2 ∧ (2 : ℕ) * x2 ≤ (6 : ℕ) * x6 ∧ |(↑x6 : ℤ) + (↑x7 : ℤ) - (↑x2 : ℤ)| ≤ (2 : ℤ)) := by
  obtain ⟨N₁, hN₁⟩ := h₁
  obtain ⟨N₂, hN₂⟩ := h₂
  refine ⟨max N₁ N₂, ?_⟩
  intro x2 hN heven h6
  by_cases hcut : x2 % 24 = 4
  · exact hN₁ x2 (le_trans (le_max_left _ _) hN) heven h6 hcut
  · exact hN₂ x2 (le_trans (le_max_right _ _) hN) heven h6 hcut

import Mathlib

-- child 1 zh: 在模 12 余 0 的子层上，模 6 余 0 的 Chen 型表示结论成立。
-- child 1 en: On the sub-class n ≡ 0 (mod 12), the Chen-type representation for n ≡ 0 (mod 6) holds.
-- child 2 zh: 在模 12 不余 0（即余 6）的子层上，同一结论成立。
-- child 2 en: On the complementary sub-class n ≢ 0 (mod 12), the same conclusion holds.

theorem Conjectures.Cuts.Cutaee6b07952fff734d4571dcc
    (h₁ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → x2 % (6 : ℕ) = (0 : ℕ) → x2 % (12 : ℕ) = (0 : ℕ) → ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ (3 : ℕ) * x6 ≤ (2 : ℕ) * x2 ∧ (2 : ℕ) * x2 ≤ (6 : ℕ) * x6 ∧ |(↑x6 : ℤ) + (↑x7 : ℤ) - (↑x2 : ℤ)| ≤ (2 : ℤ))
    (h₂ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → x2 % (6 : ℕ) = (0 : ℕ) → ¬ x2 % (12 : ℕ) = (0 : ℕ) → ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ (3 : ℕ) * x6 ≤ (2 : ℕ) * x2 ∧ (2 : ℕ) * x2 ≤ (6 : ℕ) * x6 ∧ |(↑x6 : ℤ) + (↑x7 : ℤ) - (↑x2 : ℤ)| ≤ (2 : ℤ))
    : (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → x2 % (6 : ℕ) = (0 : ℕ) → ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ (3 : ℕ) * x6 ≤ (2 : ℕ) * x2 ∧ (2 : ℕ) * x2 ≤ (6 : ℕ) * x6 ∧ |(↑x6 : ℤ) + (↑x7 : ℤ) - (↑x2 : ℤ)| ≤ (2 : ℤ)) := by
  obtain ⟨N₁, hN₁⟩ := h₁
  obtain ⟨N₂, hN₂⟩ := h₂
  refine ⟨max N₁ N₂, ?_⟩
  intro x2 hN heven h6
  by_cases hcut : x2 % 12 = 0
  · exact hN₁ x2 (le_trans (le_max_left _ _) hN) heven h6 hcut
  · exact hN₂ x2 (le_trans (le_max_right _ _) hN) heven h6 hcut


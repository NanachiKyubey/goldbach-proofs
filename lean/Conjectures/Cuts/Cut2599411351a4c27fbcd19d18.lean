import Mathlib

-- child 1 zh: 模 12 余 0 的子类上，五幂 Chen 型表示结论成立。
-- child 1 en: On the sub-class n ≡ 0 (mod 12) the five-power Chen-type representation holds.
-- child 2 zh: 模 12 不余 0 的子类上，同一结论成立。
-- child 2 en: On the complementary sub-class the same conclusion holds.
theorem Conjectures.Cuts.Cut2599411351a4c27fbcd19d18
    (h₁ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (10 : ℕ) ^ (12 : ℕ) < x2 → Even x2 → x2 % (12 : ℕ) = (0 : ℕ) → ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ ∃ (x8 : Fin (5 : ℕ) → ℕ), x2 = x6 + x7 + ∑ x9 : Fin (5 : ℕ), (2 : ℕ) ^ (x8 x9 + (1 : ℕ)))
    (h₂ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (10 : ℕ) ^ (12 : ℕ) < x2 → Even x2 → ¬ x2 % (12 : ℕ) = (0 : ℕ) → ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ ∃ (x8 : Fin (5 : ℕ) → ℕ), x2 = x6 + x7 + ∑ x9 : Fin (5 : ℕ), (2 : ℕ) ^ (x8 x9 + (1 : ℕ)))
    : (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (10 : ℕ) ^ (12 : ℕ) < x2 → Even x2 → ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ ∃ (x8 : Fin (5 : ℕ) → ℕ), x2 = x6 + x7 + ∑ x9 : Fin (5 : ℕ), (2 : ℕ) ^ (x8 x9 + (1 : ℕ))) := by
  obtain ⟨N₁, hN₁⟩ := h₁
  obtain ⟨N₂, hN₂⟩ := h₂
  refine ⟨max N₁ N₂, ?_⟩
  intro x2 hN hbig heven
  by_cases hcut : x2 % 12 = 0
  · exact hN₁ x2 (le_trans (le_max_left _ _) hN) hbig heven hcut
  · exact hN₂ x2 (le_trans (le_max_right _ _) hN) hbig heven hcut

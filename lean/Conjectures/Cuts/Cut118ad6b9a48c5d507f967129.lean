import Mathlib

-- child 1 zh: 短窗 H ≤ X/100 上，唯一表示奇数计数的正比例下界成立。
-- child 1 en: On the short-window regime H <= X/100 the positive-proportion lower bound holds.
-- child 2 zh: 长窗 H > X/100 上，同一下界成立。
-- child 2 en: The same lower bound holds on the long-window regime H > X/100.
theorem Conjectures.Cuts.Cut118ad6b9a48c5d507f967129
    (h₁ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 x4 : ℕ), x2 ≤ x3 → x3 ≤ x4 ^ (2 : ℕ) → x4 ≤ x3 → x4 ≤ x3 / (100 : ℕ) → x1 * ↑x4 ≤ ↑{x8 ∈ Finset.Ico x3 (x3 + x4 / (2 : ℕ)) | Odd x8 ∧ {x9 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x8) | Nat.Prime (x8 - (2 : ℕ) ^ x9)}.card = (1 : ℕ)}.card)
    (h₂ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 x4 : ℕ), x2 ≤ x3 → x3 ≤ x4 ^ (2 : ℕ) → x4 ≤ x3 → ¬ x4 ≤ x3 / (100 : ℕ) → x1 * ↑x4 ≤ ↑{x8 ∈ Finset.Ico x3 (x3 + x4 / (2 : ℕ)) | Odd x8 ∧ {x9 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x8) | Nat.Prime (x8 - (2 : ℕ) ^ x9)}.card = (1 : ℕ)}.card)
    : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 x4 : ℕ), x2 ≤ x3 → x3 ≤ x4 ^ (2 : ℕ) → x4 ≤ x3 → x1 * ↑x4 ≤ ↑{x8 ∈ Finset.Ico x3 (x3 + x4 / (2 : ℕ)) | Odd x8 ∧ {x9 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x8) | Nat.Prime (x8 - (2 : ℕ) ^ x9)}.card = (1 : ℕ)}.card) := by
  obtain ⟨c₁, hc₁, N₁, hN₁⟩ := h₁
  obtain ⟨c₂, hc₂, N₂, hN₂⟩ := h₂
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, max N₁ N₂, ?_⟩
  intro x3 x4 hN hsq hx43
  by_cases hcut : x4 ≤ x3 / 100
  · have hb := hN₁ x3 x4 (le_trans (le_max_left _ _) hN) hsq hx43 hcut
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)) hb
  · have hb := hN₂ x3 x4 (le_trans (le_max_right _ _) hN) hsq hx43 hcut
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)) hb

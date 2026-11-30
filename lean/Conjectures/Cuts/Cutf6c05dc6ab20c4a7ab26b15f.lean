import Mathlib

-- child 1 zh: 长窗区（x3 ≤ 2·x4）：窗口长度至少为目标的八分之一，右上四分之一内被唯一表示为素数加二幂的奇数占正比例。
-- child 1 en: Long window regime (x3 <= 2*x4): the window length is at least an eighth of the target, and the odd numbers of the upper quarter that are uniquely a prime plus a power of two keep a positive share.
-- child 2 zh: 短窗区（2·x4 < x3 ≤ x4^2）：窗口长度小于目标的八分之一，右上四分之一内被唯一表示的奇数仍占正比例。
-- child 2 en: Short window regime (2*x4 < x3 <= x4^2): the window length is below an eighth of the target, and the odd numbers of the upper quarter that are uniquely a prime plus a power of two still keep a positive share.
--
-- The cut is on the ratio of the target x3 to the window length x4, not on the window
-- itself: the two pieces cover the whole admissible range x4 <= x3 <= x4^2, and one case
-- split on x3 <= 2*x4 recombines them. The counting set is left untouched, so the only
-- new content carried by each piece is its regime, and the common constant is the
-- minimum of the two piece constants while the common threshold is the maximum of the
-- two piece thresholds.

theorem Conjectures.Cuts.Cutf6c05dc6ab20c4a7ab26b15f
    (h₁ : ∃ (c : ℝ), (0 : ℝ) < c ∧ ∃ (T : ℕ), ∀ (x3 x4 : ℕ),
      T ≤ x3 → x3 ≤ x4 ^ (2 : ℕ) → x4 ≤ x3 → x3 ≤ 2 * x4 →
      c * ↑x4 ≤ ↑{x8 ∈ Finset.Ico (x3 + (3 : ℕ) * x4 / (4 : ℕ)) (x3 + x4) |
        Odd x8 ∧ {x9 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x8) |
          Nat.Prime (x8 - (2 : ℕ) ^ x9)}.card = (1 : ℕ)}.card)
    (h₂ : ∃ (c : ℝ), (0 : ℝ) < c ∧ ∃ (T : ℕ), ∀ (x3 x4 : ℕ),
      T ≤ x3 → x3 ≤ x4 ^ (2 : ℕ) → x4 ≤ x3 → ¬(x3 ≤ 2 * x4) →
      c * ↑x4 ≤ ↑{x8 ∈ Finset.Ico (x3 + (3 : ℕ) * x4 / (4 : ℕ)) (x3 + x4) |
        Odd x8 ∧ {x9 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x8) |
          Nat.Prime (x8 - (2 : ℕ) ^ x9)}.card = (1 : ℕ)}.card) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 x4 : ℕ), x2 ≤ x3 →
      x3 ≤ x4 ^ (2 : ℕ) → x4 ≤ x3 →
      x1 * ↑x4 ≤ ↑{x8 ∈ Finset.Ico (x3 + (3 : ℕ) * x4 / (4 : ℕ)) (x3 + x4) |
        Odd x8 ∧ {x9 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x8) |
          Nat.Prime (x8 - (2 : ℕ) ^ x9)}.card = (1 : ℕ)}.card) := by
  obtain ⟨c₁, hc₁, T₁, hT₁⟩ := h₁
  obtain ⟨c₂, hc₂, T₂, hT₂⟩ := h₂
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, max T₁ T₂, ?_⟩
  intro x3 x4 hx3 hx4sq hx4le
  by_cases hreg : x3 ≤ 2 * x4
  · have hb := hT₁ x3 x4 (le_trans (le_max_left _ _) hx3) hx4sq hx4le hreg
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg x4)).trans hb
  · have hb := hT₂ x3 x4 (le_trans (le_max_right _ _) hx3) hx4sq hx4le hreg
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg x4)).trans hb

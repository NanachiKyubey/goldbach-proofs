import Mathlib

-- child 1 zh: 奇偶性拆分的第一支：秩为偶数的布尔矩阵存在满足面积界的大单色矩形。
-- child 1 en: Parity split, first branch: Boolean matrices of even rank have a large monochromatic rectangle with the area bound.
-- child 2 zh: 奇偶性拆分的第二支：同一结论只对秩为奇数的布尔矩阵成立。
-- child 2 en: Parity split, second branch: the same conclusion for Boolean matrices of odd rank only.

theorem Conjectures.Cuts.Cuta2783466de811971e92294ed
    (hEven : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x8 : Fin x2) (x9 : Fin x3), x4 x8 x9 = (0 : ℝ) ∨ x4 x8 x9 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → (1000 : ℕ) ≤ x4.rank → Even x4.rank → ∃ (x11 : Finset (Fin x2)) (x12 : Finset (Fin x3)) (x13 : ℝ), (∀ x14 ∈ x11, ∀ x16 ∈ x12, x4 x14 x16 = x13) ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x11.card : ℝ) * (↑x12.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) ∧ (0 : ℝ) < x1)
    (hOdd : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x8 : Fin x2) (x9 : Fin x3), x4 x8 x9 = (0 : ℝ) ∨ x4 x8 x9 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → (1000 : ℕ) ≤ x4.rank → Odd x4.rank → ∃ (x11 : Finset (Fin x2)) (x12 : Finset (Fin x3)) (x13 : ℝ), (∀ x14 ∈ x11, ∀ x16 ∈ x12, x4 x14 x16 = x13) ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x11.card : ℝ) * (↑x12.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) ∧ (0 : ℝ) < x1)
    : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x8 : Fin x2) (x9 : Fin x3), x4 x8 x9 = (0 : ℝ) ∨ x4 x8 x9 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → (1000 : ℕ) ≤ x4.rank → ∃ (x11 : Finset (Fin x2)) (x12 : Finset (Fin x3)) (x13 : ℝ), (∀ x14 ∈ x11, ∀ x16 ∈ x12, x4 x14 x16 = x13) ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x11.card : ℝ) * (↑x12.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) ∧ (0 : ℝ) < x1) := by
  obtain ⟨c₁, hc₁, h1⟩ := hEven
  obtain ⟨c₂, hc₂, h2⟩ := hOdd
  refine ⟨max c₁ c₂, lt_of_lt_of_le hc₁ (le_max_left c₁ c₂), ?_⟩
  intro x2 x3 x4 hx2 hx1000 hx3 hb hr hrk
  have hp : (0 : ℝ) ≤ (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ) :=
    Real.rpow_nonneg (Nat.cast_nonneg x4.rank) _
  rcases Nat.even_or_odd x4.rank with he | ho
  · obtain ⟨x11, x12, x13, hmono, hsize, _hpos⟩ := h1 x2 x3 x4 hx2 hx1000 hx3 hb hr hrk he
    refine ⟨x11, x12, x13, hmono, ?_, lt_of_lt_of_le hc₁ (le_max_left c₁ c₂)⟩
    have hexp : c₁ * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ) ≤ max c₁ c₂ * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left c₁ c₂) hp
    have hrp : Real.rpow (2 : ℝ) (c₁ * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) ≤ Real.rpow (2 : ℝ) (max c₁ c₂ * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    exact le_trans hsize (mul_le_mul_of_nonneg_left hrp (mul_nonneg (Nat.cast_nonneg x11.card) (Nat.cast_nonneg x12.card)))
  · obtain ⟨x11, x12, x13, hmono, hsize, _hpos⟩ := h2 x2 x3 x4 hx2 hx1000 hx3 hb hr hrk ho
    refine ⟨x11, x12, x13, hmono, ?_, lt_of_lt_of_le hc₂ (le_max_right c₁ c₂)⟩
    have hexp : c₂ * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ) ≤ max c₁ c₂ * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_right c₁ c₂) hp
    have hrp : Real.rpow (2 : ℝ) (c₂ * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) ≤ Real.rpow (2 : ℝ) (max c₁ c₂ * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    exact le_trans hsize (mul_le_mul_of_nonneg_left hrp (mul_nonneg (Nat.cast_nonneg x11.card) (Nat.cast_nonneg x12.card)))

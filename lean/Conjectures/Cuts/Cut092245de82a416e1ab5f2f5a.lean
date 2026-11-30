import Mathlib

-- child 1 zh: 宽矩阵分支：行数不超过列数时，存在统一正常数满足单色矩形面积下界。
-- child 1 en: Wide-matrix branch: when the row count is at most the column count, a single positive
-- constant satisfies the monochromatic-rectangle area lower bound.
-- child 2 zh: 窄矩阵分支：列数小于行数时，存在统一正常数满足同一面积下界。
-- child 2 en: Narrow-matrix branch: when the column count is strictly less than the row count, a
-- single positive constant satisfies the same area lower bound.
-- 两分支按宽窄互补覆盖所有矩阵，主证明用两常数的最大值合并，即转置对称性归一化到行数不超过列数。

theorem Conjectures.Cuts.Cut092245de82a416e1ab5f2f5a
    (h₁ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → (0 : ℕ) < x3 → x2 ≤ x3 → (∀ (x8 : Fin x2) (x9 : Fin x3), x4 x8 x9 = (0 : ℝ) ∨ x4 x8 x9 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → (1000 : ℕ) ≤ x4.rank → ∃ (x11 : Finset (Fin x2)) (x12 : Finset (Fin x3)) (x13 : ℝ), (∀ x14 ∈ x11, ∀ x16 ∈ x12, x4 x14 x16 = x13) ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x11.card : ℝ) * (↑x12.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) ∧ (0 : ℝ) < x1)
    (h₂ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → (0 : ℕ) < x3 → x3 < x2 → (∀ (x8 : Fin x2) (x9 : Fin x3), x4 x8 x9 = (0 : ℝ) ∨ x4 x8 x9 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → (1000 : ℕ) ≤ x4.rank → ∃ (x11 : Finset (Fin x2)) (x12 : Finset (Fin x3)) (x13 : ℝ), (∀ x14 ∈ x11, ∀ x16 ∈ x12, x4 x14 x16 = x13) ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x11.card : ℝ) * (↑x12.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) ∧ (0 : ℝ) < x1) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x8 : Fin x2) (x9 : Fin x3), x4 x8 x9 = (0 : ℝ) ∨ x4 x8 x9 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → (1000 : ℕ) ≤ x4.rank → ∃ (x11 : Finset (Fin x2)) (x12 : Finset (Fin x3)) (x13 : ℝ), (∀ x14 ∈ x11, ∀ x16 ∈ x12, x4 x14 x16 = x13) ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x11.card : ℝ) * (↑x12.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) ∧ (0 : ℝ) < x1) := by
  obtain ⟨c1, hc1, H1⟩ := h₁
  obtain ⟨c2, hc2, H2⟩ := h₂
  refine ⟨max c1 c2, lt_of_lt_of_le hc1 (le_max_left _ _), ?_⟩
  intro x2 x3 x4 hx2 hx1000 hx3 hb hr hr1000
  by_cases hle : x2 ≤ x3
  · obtain ⟨w1, w2, w12, hmono, hsize, hred⟩ := H1 x2 x3 x4 hx2 hx1000 hx3 hle hb hr hr1000
    refine ⟨w1, w2, w12, hmono, ?_, ?_⟩
    · have hr0 : (0 : ℝ) ≤ (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ) := Real.rpow_nonneg (by positivity) _
      have hcm : c1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ) ≤ max c1 c2 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ) := by
        exact mul_le_mul_of_nonneg_right (le_max_left c1 c2) hr0
      have h2le : Real.rpow (2 : ℝ) (c1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) ≤ Real.rpow (2 : ℝ) (max c1 c2 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hcm
      calc (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑w1.card : ℝ) * (↑w2.card : ℝ) * Real.rpow (2 : ℝ) (c1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) := hsize
        _ ≤ (↑w1.card : ℝ) * (↑w2.card : ℝ) * Real.rpow (2 : ℝ) (max c1 c2 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) := by
            exact mul_le_mul_of_nonneg_left h2le (by positivity)
    · exact lt_of_lt_of_le hc1 (le_max_left c1 c2)
  · have hle' : x3 < x2 := Nat.lt_of_not_ge hle
    obtain ⟨w1, w2, w12, hmono, hsize, hred⟩ := H2 x2 x3 x4 hx2 hx1000 hx3 hle' hb hr hr1000
    refine ⟨w1, w2, w12, hmono, ?_, ?_⟩
    · have hr0 : (0 : ℝ) ≤ (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ) := Real.rpow_nonneg (by positivity) _
      have hcm : c2 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ) ≤ max c1 c2 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ) := by
        exact mul_le_mul_of_nonneg_right (le_max_right c1 c2) hr0
      have h2le : Real.rpow (2 : ℝ) (c2 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) ≤ Real.rpow (2 : ℝ) (max c1 c2 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hcm
      calc (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑w1.card : ℝ) * (↑w2.card : ℝ) * Real.rpow (2 : ℝ) (c2 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) := hsize
        _ ≤ (↑w1.card : ℝ) * (↑w2.card : ℝ) * Real.rpow (2 : ℝ) (max c1 c2 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) := by
            exact mul_le_mul_of_nonneg_left h2le (by positivity)
    · exact lt_of_lt_of_le hc1 (le_max_left c1 c2)

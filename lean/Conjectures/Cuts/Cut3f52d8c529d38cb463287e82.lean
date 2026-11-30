import Mathlib

-- child 1 zh: 秩为偶数的布尔矩阵满足目标近单色矩形面积下界。
-- child 1 en: Boolean matrices of even rank satisfy the target near-monochromatic rectangle bound.
-- child 2 zh: 秩为奇数的布尔矩阵满足同一面积下界。
-- child 2 en: Boolean matrices of odd rank satisfy the same rectangle area bound.

theorem Conjectures.Cuts.Cut3f52d8c529d38cb463287e82
    (h₁ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x8 : Fin x2) (x9 : Fin x3), x4 x8 x9 = (0 : ℝ) ∨ x4 x8 x9 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → Even x4.rank → ∃ (x10 : Finset (Fin x2)) (x11 : Finset (Fin x3)) (x12 : ℝ), (x12 = (0 : ℝ) ∨ x12 = (1 : ℝ)) ∧ (4 : ℕ) * (x4.rank + (1 : ℕ)) * {x13 ∈ x10.product x11 | x4 x13.1 x13.2 ≠ x12}.card ≤ x10.card * x11.card ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x10.card : ℝ) * (↑x11.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)))
    (h₂ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x8 : Fin x2) (x9 : Fin x3), x4 x8 x9 = (0 : ℝ) ∨ x4 x8 x9 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → Odd x4.rank → ∃ (x10 : Finset (Fin x2)) (x11 : Finset (Fin x3)) (x12 : ℝ), (x12 = (0 : ℝ) ∨ x12 = (1 : ℝ)) ∧ (4 : ℕ) * (x4.rank + (1 : ℕ)) * {x13 ∈ x10.product x11 | x4 x13.1 x13.2 ≠ x12}.card ≤ x10.card * x11.card ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x10.card : ℝ) * (↑x11.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ))) :
    ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x8 : Fin x2) (x9 : Fin x3), x4 x8 x9 = (0 : ℝ) ∨ x4 x8 x9 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → ∃ (x10 : Finset (Fin x2)) (x11 : Finset (Fin x3)) (x12 : ℝ), (x12 = (0 : ℝ) ∨ x12 = (1 : ℝ)) ∧ (4 : ℕ) * (x4.rank + (1 : ℕ)) * {x13 ∈ x10.product x11 | x4 x13.1 x13.2 ≠ x12}.card ≤ x10.card * x11.card ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x10.card : ℝ) * (↑x11.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) := by
  obtain ⟨c1, hc1, H1⟩ := h₁
  obtain ⟨c2, hc2, H2⟩ := h₂
  refine ⟨max c1 c2, lt_of_lt_of_le hc1 (le_max_left c1 c2), ?_⟩
  intro x2 x3 x4 hx2 hx2big hx3 hb hr
  have hexp0 : (0 : ℝ) ≤ (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ) :=
    Real.rpow_nonneg (Nat.cast_nonneg x4.rank) _
  rcases Nat.even_or_odd x4.rank with he | ho
  · obtain ⟨A, B, v, hv, herr, harea⟩ := H1 x2 x3 x4 hx2 hx2big hx3 hb hr he
    refine ⟨A, B, v, hv, herr, ?_⟩
    have hle : c1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ) ≤
        max c1 c2 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left c1 c2) hexp0
    have hp : Real.rpow (2 : ℝ) (c1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) ≤
        Real.rpow (2 : ℝ) (max c1 c2 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
    exact le_trans harea (mul_le_mul_of_nonneg_left hp (by positivity))
  · obtain ⟨A, B, v, hv, herr, harea⟩ := H2 x2 x3 x4 hx2 hx2big hx3 hb hr ho
    refine ⟨A, B, v, hv, herr, ?_⟩
    have hle : c2 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ) ≤
        max c1 c2 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_right c1 c2) hexp0
    have hp : Real.rpow (2 : ℝ) (c2 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) ≤
        Real.rpow (2 : ℝ) (max c1 c2 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
    exact le_trans harea (mul_le_mul_of_nonneg_left hp (by positivity))

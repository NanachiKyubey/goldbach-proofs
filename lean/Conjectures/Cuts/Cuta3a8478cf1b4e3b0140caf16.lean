import Mathlib

-- child 1 en: Monochromatic rectangle bound at high rank when the row count is at most the square of the rank.
-- child 1 zh: 当行数不超过秩的平方时，建立高秩布尔矩阵的单色子矩形面积下界。
-- child 2 en: Monochromatic rectangle bound at high rank when the row count strictly exceeds the square of the rank.
-- child 2 zh: 当行数严格大于秩的平方时，建立高秩布尔矩阵的单色子矩形面积下界。

theorem Conjectures.Cuts.Cuta3a8478cf1b4e3b0140caf16
    (h_small : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ),
      (0 : ℕ) < x2 → (0 : ℕ) < x3 →
      (∀ (x7 : Fin x2) (x8 : Fin x3), x4 x7 x8 = (0 : ℝ) ∨ x4 x7 x8 = (1 : ℝ)) →
      (1 : ℕ) ≤ x4.rank → (1000 : ℕ) ≤ x4.rank → x2 ≤ x4.rank ^ (2 : ℕ) →
      ∃ (x10 : Finset (Fin x2)) (x11 : Finset (Fin x3)) (x12 : ℝ),
        (∀ x13 ∈ x10, ∀ x15 ∈ x11, x4 x13 x15 = x12) ∧
        (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x10.card : ℝ) * (↑x11.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)))
    (h_large : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ),
      (0 : ℕ) < x2 → (0 : ℕ) < x3 →
      (∀ (x7 : Fin x2) (x8 : Fin x3), x4 x7 x8 = (0 : ℝ) ∨ x4 x7 x8 = (1 : ℝ)) →
      (1 : ℕ) ≤ x4.rank → (1000 : ℕ) ≤ x4.rank → x4.rank ^ (2 : ℕ) < x2 →
      ∃ (x10 : Finset (Fin x2)) (x11 : Finset (Fin x3)) (x12 : ℝ),
        (∀ x13 ∈ x10, ∀ x15 ∈ x11, x4 x13 x15 = x12) ∧
        (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x10.card : ℝ) * (↑x11.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ))) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ),
      (0 : ℕ) < x2 → (0 : ℕ) < x3 →
      (∀ (x7 : Fin x2) (x8 : Fin x3), x4 x7 x8 = (0 : ℝ) ∨ x4 x7 x8 = (1 : ℝ)) →
      (1 : ℕ) ≤ x4.rank → (1000 : ℕ) ≤ x4.rank →
      ∃ (x10 : Finset (Fin x2)) (x11 : Finset (Fin x3)) (x12 : ℝ),
        (∀ x13 ∈ x10, ∀ x15 ∈ x11, x4 x13 x15 = x12) ∧
        (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x10.card : ℝ) * (↑x11.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ))) := by
  obtain ⟨c1, hc1, hs⟩ := h_small
  obtain ⟨c2, hc2, hl⟩ := h_large
  refine ⟨max c1 c2, lt_of_lt_of_le hc1 (le_max_left c1 c2), fun m n M hm hn hbool hr1 hr1000 => ?_⟩
  have hr_nonneg : 0 ≤ (M.rank : ℝ).rpow (49999 / 100000 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rcases le_or_gt m (M.rank ^ 2) with hle | hgt
  · obtain ⟨R, C, v, hmono, harea⟩ := hs m n M hm hn hbool hr1 hr1000 hle
    refine ⟨R, C, v, hmono, harea.trans ?_⟩
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right (le_max_left c1 c2) hr_nonneg)
  · obtain ⟨R, C, v, hmono, harea⟩ := hl m n M hm hn hbool hr1 hr1000 hgt
    refine ⟨R, C, v, hmono, harea.trans ?_⟩
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right (le_max_right c1 c2) hr_nonneg)

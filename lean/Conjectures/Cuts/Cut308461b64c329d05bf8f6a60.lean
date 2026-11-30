import Mathlib

-- Cut of L-log-rank-cut-f343e789811aac62c6475928 into two rank regimes at the threshold 1000.
-- The frozen parent already requires more than 1000 rows, so a row-count split would be
-- degenerate; the remaining free parameter is the rank, which drives the exponent via
-- rpow 2 (x1 * rank ^ (49999 / 100000)).  Monotonicity of the bound in the constant lets
-- the two regimes be combined by taking the maximum constant.
--
-- child 1 zh: 秩不超过 1000 的布尔矩阵存在密度至少 2^(−C·r^0.49999) 的单色矩形，常数在整档有界秩上统一。
-- child 1 en: Boolean matrices of rank at most 1000 carry a monochromatic rectangle of density at least
--   2^(−C·r^0.49999), with one constant uniform over the whole bounded-rank regime.
-- child 2 zh: 秩不小于 1000 的布尔矩阵在同一形式下存在单色矩形，常数与有界秩档独立。
-- child 2 en: Boolean matrices of rank at least 1000 obey the same density lower bound with an
--   independent constant; the two regimes overlap only at rank 1000.

theorem Conjectures.Cuts.Cut308461b64c329d05bf8f6a60
    (h₁ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x8 : Fin x2) (x9 : Fin x3), x4 x8 x9 = (0 : ℝ) ∨ x4 x8 x9 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → x4.rank ≤ 1000 → ∃ (x10 : Finset (Fin x2)) (x11 : Finset (Fin x3)) (x12 : ℝ), (∀ x13 ∈ x10, ∀ x15 ∈ x11, x4 x13 x15 = x12) ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x10.card : ℝ) * (↑x11.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)))
    (h₂ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x8 : Fin x2) (x9 : Fin x3), x4 x8 x9 = (0 : ℝ) ∨ x4 x8 x9 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → 1000 ≤ x4.rank → ∃ (x10 : Finset (Fin x2)) (x11 : Finset (Fin x3)) (x12 : ℝ), (∀ x13 ∈ x10, ∀ x15 ∈ x11, x4 x13 x15 = x12) ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x10.card : ℝ) * (↑x11.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ))) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x8 : Fin x2) (x9 : Fin x3), x4 x8 x9 = (0 : ℝ) ∨ x4 x8 x9 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → ∃ (x10 : Finset (Fin x2)) (x11 : Finset (Fin x3)) (x12 : ℝ), (∀ x13 ∈ x10, ∀ x15 ∈ x11, x4 x13 x15 = x12) ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x10.card : ℝ) * (↑x11.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ))) := by
  obtain ⟨N1, hN1, hsmall⟩ := h₁
  obtain ⟨N2, hN2, hlarge⟩ := h₂
  refine ⟨max N1 N2, lt_of_lt_of_le hN1 (le_max_left N1 N2), ?_⟩
  intro x2 x3 x4 hx2pos hx2 hx3 hbool hrank
  by_cases hle : x4.rank ≤ 1000
  · obtain ⟨x10, x11, x12, hrect, hbound⟩ := hsmall x2 x3 x4 hx2pos hx2 hx3 hbool hrank hle
    refine ⟨x10, x11, x12, hrect, le_trans hbound ?_⟩
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_right (le_max_left N1 N2) (Real.rpow_nonneg (Nat.cast_nonneg x4.rank) _)
  · obtain ⟨x10, x11, x12, hrect, hbound⟩ := hlarge x2 x3 x4 hx2pos hx2 hx3 hbool hrank (by omega)
    refine ⟨x10, x11, x12, hrect, le_trans hbound ?_⟩
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_right (le_max_right N1 N2) (Real.rpow_nonneg (Nat.cast_nonneg x4.rank) _)

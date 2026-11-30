import Mathlib

-- child 1 zh: 任意非空 0-1 实矩阵都存在单色子矩阵，其面积乘以 2 的矩阵秩加 1 次方至少为总面积。
-- child 1 en: Every nonempty Boolean real matrix admits a monochromatic submatrix whose area times 2 to the rank plus 1 is at least the total area.
-- child 2 zh: 在高秩情形（矩阵秩严格大于 R 的 49999/100000 次方）下，维数不超过 2 的 R 次方的 0-1 实矩阵仍满足目标单色矩形下界。
-- child 2 en: In the high-rank regime where the matrix rank strictly exceeds R to the 49999/100000, every Boolean real matrix of dimensions at most 2 to the R still satisfies the target monochromatic rectangle lower bound.
theorem Conjectures.Cuts.Cutc126be1ee896fced2eb1d79f
  (h1 : ∀ (m n : ℕ), 0 < m → 0 < n → ∀ (M : Matrix (Fin m) (Fin n) ℝ),
    (∀ i j, M i j = 0 ∨ M i j = 1) →
    ∃ (A : Finset (Fin m)) (B : Finset (Fin n)) (v : ℝ),
      (∀ i ∈ A, ∀ j ∈ B, M i j = v) ∧
      (m : ℝ) * (n : ℝ) ≤ (A.card : ℝ) * (B.card : ℝ) * (2 : ℝ) ^ (M.rank + 1))
  (h2 : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 x4 : ℕ), (1000 : ℕ) ≤ x2 → (0 : ℕ) < x3 → (0 : ℕ) < x4 → x3 ≤ (2 : ℕ) ^ x2 → x4 ≤ (2 : ℕ) ^ x2 → ∀ (x10 : Matrix (Fin x3) (Fin x4) ℝ), (∀ (x11 : Fin x3) (x12 : Fin x4), x10 x11 x12 = (0 : ℝ) ∨ x10 x11 x12 = (1 : ℝ)) → x10.rank ≤ x2 → (↑x2 : ℝ).rpow (49999 / 100000 : ℝ) < (x10.rank : ℝ) → ∃ (x13 : Finset (Fin x3)) (x14 : Finset (Fin x4)) (x15 : ℝ), (∀ x16 ∈ x13, ∀ x18 ∈ x14, x10 x16 x18 = x15) ∧ (↑x3 : ℝ) * (↑x4 : ℝ) ≤ (↑x13.card : ℝ) * (↑x14.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x2 : ℝ).rpow (49999 / 100000 : ℝ))) :
  (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 x4 : ℕ), (1000 : ℕ) ≤ x2 → (0 : ℕ) < x3 → (0 : ℕ) < x4 → x3 ≤ (2 : ℕ) ^ x2 → x4 ≤ (2 : ℕ) ^ x2 → ∀ (x10 : Matrix (Fin x3) (Fin x4) ℝ), (∀ (x11 : Fin x3) (x12 : Fin x4), x10 x11 x12 = (0 : ℝ) ∨ x10 x11 x12 = (1 : ℝ)) → x10.rank ≤ x2 → ∃ (x13 : Finset (Fin x3)) (x14 : Finset (Fin x4)) (x15 : ℝ), (∀ x16 ∈ x13, ∀ x18 ∈ x14, x10 x16 x18 = x15) ∧ (↑x3 : ℝ) * (↑x4 : ℝ) ≤ (↑x13.card : ℝ) * (↑x14.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x2 : ℝ).rpow (49999 / 100000 : ℝ))) := by
  rcases h2 with ⟨C2, hC2_pos, h2_all⟩
  refine ⟨max C2 2, lt_of_lt_of_le hC2_pos (le_max_left C2 2), ?_⟩
  intro R m n hR hm hn hm2 hn2 M hM01 hrank
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by
    exact_mod_cast (le_trans (by decide : 1 ≤ 1000) hR)
  have hrpow_ge1 : (1 : ℝ) ≤ (R : ℝ).rpow (49999 / 100000 : ℝ) :=
    Real.one_le_rpow hR1 (by norm_num)
  have hrpow_nonneg : (0 : ℝ) ≤ (R : ℝ).rpow (49999 / 100000 : ℝ) :=
    le_trans (by norm_num) hrpow_ge1
  rcases le_or_gt (M.rank : ℝ) ((R : ℝ).rpow (49999 / 100000 : ℝ)) with hlow | hhigh
  · rcases h1 m n hm hn M hM01 with ⟨A, B, v, hmono, hbound⟩
    refine ⟨A, B, v, hmono, ?_⟩
    have hexp : ((M.rank + 1 : ℕ) : ℝ) ≤ max C2 2 * (R : ℝ).rpow (49999 / 100000 : ℝ) := by
      have h1_le : ((M.rank + 1 : ℕ) : ℝ) ≤ (2 : ℝ) * (R : ℝ).rpow (49999 / 100000 : ℝ) := by
        push_cast
        linarith
      have h2_le : (2 : ℝ) * (R : ℝ).rpow (49999 / 100000 : ℝ) ≤
          max C2 2 * (R : ℝ).rpow (49999 / 100000 : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_right C2 2) hrpow_nonneg
      exact le_trans h1_le h2_le
    have hpow : (2 : ℝ) ^ (M.rank + 1) ≤
        Real.rpow (2 : ℝ) (max C2 2 * (R : ℝ).rpow (49999 / 100000 : ℝ)) := by
      rw [← Real.rpow_natCast (2 : ℝ) (M.rank + 1)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    have hAB_nonneg : (0 : ℝ) ≤ (A.card : ℝ) * (B.card : ℝ) := by positivity
    exact le_trans hbound (mul_le_mul_of_nonneg_left hpow hAB_nonneg)
  · rcases h2_all R m n hR hm hn hm2 hn2 M hM01 hrank hhigh with ⟨A, B, v, hmono, hbound⟩
    refine ⟨A, B, v, hmono, ?_⟩
    have hexp : C2 * (R : ℝ).rpow (49999 / 100000 : ℝ) ≤
        max C2 2 * (R : ℝ).rpow (49999 / 100000 : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left C2 2) hrpow_nonneg
    have hpow : Real.rpow (2 : ℝ) (C2 * (R : ℝ).rpow (49999 / 100000 : ℝ)) ≤
        Real.rpow (2 : ℝ) (max C2 2 * (R : ℝ).rpow (49999 / 100000 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    have hAB_nonneg : (0 : ℝ) ≤ (A.card : ℝ) * (B.card : ℝ) := by positivity
    exact le_trans hbound (mul_le_mul_of_nonneg_left hpow hAB_nonneg)

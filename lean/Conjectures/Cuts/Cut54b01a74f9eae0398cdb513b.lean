import Mathlib

-- child 1 zh: 不同的行模式数至多为实秩平方时，存在目标尺度的近单色矩形；允许每种行任意重复。
-- child 1 en: With at most rank squared distinct row patterns, find a near-monochromatic rectangle at the target scale, allowing arbitrary row multiplicities.
-- child 2 zh: 不同的行模式数超过实秩平方时，证明同一尺度的近单色矩形界。
-- child 2 en: Establish the same near-monochromatic rectangle bound when the number of distinct row patterns exceeds rank squared.

theorem Conjectures.Cuts.Cut54b01a74f9eae0398cdb513b
    (hFew : ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
      0 < m → 0 < n → (∀ i j, M i j = 0 ∨ M i j = 1) → 1 ≤ M.rank →
      (Set.range M).ncard ≤ M.rank ^ 2 → ∃ (A : Finset (Fin m)) (B : Finset (Fin n)) (v : ℝ),
        (v = 0 ∨ v = 1) ∧
        4 * (M.rank + 1) * ((A.product B).filter (fun ij => M ij.1 ij.2 ≠ v)).card ≤
          A.card * B.card ∧
        (m : ℝ) * n ≤ (A.card : ℝ) * B.card * Real.rpow 2
          (C * Real.rpow (M.rank : ℝ) (49999 / 100000 : ℝ)))
    (hMany : ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
      0 < m → 0 < n → (∀ i j, M i j = 0 ∨ M i j = 1) → 1 ≤ M.rank →
      M.rank ^ 2 < (Set.range M).ncard → ∃ (A : Finset (Fin m)) (B : Finset (Fin n)) (v : ℝ),
        (v = 0 ∨ v = 1) ∧
        4 * (M.rank + 1) * ((A.product B).filter (fun ij => M ij.1 ij.2 ≠ v)).card ≤
          A.card * B.card ∧
        (m : ℝ) * n ≤ (A.card : ℝ) * B.card * Real.rpow 2
          (C * Real.rpow (M.rank : ℝ) (49999 / 100000 : ℝ))) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x7 : Fin x2) (x8 : Fin x3), x4 x7 x8 = (0 : ℝ) ∨ x4 x7 x8 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → ∃ (x9 : Finset (Fin x2)) (x10 : Finset (Fin x3)) (x11 : ℝ), (x11 = (0 : ℝ) ∨ x11 = (1 : ℝ)) ∧ (4 : ℕ) * (x4.rank + (1 : ℕ)) * {x12 ∈ x9.product x10 | x4 x12.1 x12.2 ≠ x11}.card ≤ x9.card * x10.card ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x9.card : ℝ) * (↑x10.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ))) := by
  classical
  obtain ⟨C₁, hC₁, hfew⟩ := hFew
  obtain ⟨C₂, hC₂, hmany⟩ := hMany
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left C₁ C₂), ?_⟩
  intro m n M hm hn hbool hrank
  by_cases hle : (Set.range M).ncard ≤ M.rank ^ 2
  · obtain ⟨A, B, v, hv, herr, hbound⟩ := hfew m n M hm hn hbool hrank hle
    refine ⟨A, B, v, hv, herr, le_trans hbound ?_⟩
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_right (le_max_left C₁ C₂)
      (Real.rpow_nonneg (Nat.cast_nonneg M.rank) _)
  · obtain ⟨A, B, v, hv, herr, hbound⟩ :=
      hmany m n M hm hn hbool hrank (Nat.lt_of_not_ge hle)
    refine ⟨A, B, v, hv, herr, le_trans hbound ?_⟩
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_right (le_max_right C₁ C₂)
      (Real.rpow_nonneg (Nat.cast_nonneg M.rank) _)

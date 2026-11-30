import Mathlib

-- child 1 zh: 在父题定义域内选择部分行与列，用有限个布尔中心覆盖所选行；逐行汉明误差受控，覆盖数与保留面积的总成本满足指数300的预算。
-- child 1 en: On the parent domain, find a Boolean codebook covering selected rows on selected columns, with rowwise Hamming error control and a joint codebook-size and retained-area budget at exponent 300.
-- child 2 zh: 一般有限行覆盖的提取引理：从k个布尔中心中选大纤维与中心多数位，保持误差预算，面积只损失至多2k倍。
-- child 2 en: For any finite row codebook, a largest fibre and its centre majority yield a Boolean rectangle with the requested error budget and area loss at most twice the codebook size.

theorem Conjectures.Cuts.Cut5d65e2dbdf01210f3a46b10f
    (hCover : ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
      0 < m → 0 < n → (∀ i j, M i j = 0 ∨ M i j = 1) →
      1 ≤ M.rank → M.rank ^ 2 < (Set.range M).ncard →
      M.rank ^ 2 < (Set.range M.transpose).ncard →
      Real.rpow 2 (300 * Real.rpow (M.rank : ℝ) (49999 / 100000 : ℝ)) <
        ((Set.range M).ncard : ℝ) → Even m →
      ∃ k : ℕ, 0 < k ∧ ∃ (R : Finset (Fin m)) (D : Finset (Fin n))
        (centre : Fin k → Fin n → ℝ) (label : Fin m → Fin k),
        (∀ a j, j ∈ D → centre a j = 0 ∨ centre a j = 1) ∧
        (∀ i ∈ R, 2 * (4 * (M.rank + 1)) *
          (D.filter (fun j => M i j ≠ centre (label i) j)).card ≤ D.card) ∧
        (m : ℝ) * n * k ≤ (R.card : ℝ) * D.card *
          Real.rpow 2 (300 * Real.rpow (M.rank : ℝ) (49999 / 100000 : ℝ)))
    (hExtract : ∀ (m n k d : ℕ) (M : Matrix (Fin m) (Fin n) ℝ)
        (R : Finset (Fin m)) (D : Finset (Fin n))
        (centre : Fin k → Fin n → ℝ) (label : Fin m → Fin k),
      0 < k →
      (∀ a j, j ∈ D → centre a j = 0 ∨ centre a j = 1) →
      (∀ i ∈ R, 2 * d *
        (D.filter (fun j => M i j ≠ centre (label i) j)).card ≤ D.card) →
      ∃ (A : Finset (Fin m)) (B : Finset (Fin n)) (v : ℝ),
        A ⊆ R ∧ B ⊆ D ∧ (v = 0 ∨ v = 1) ∧
        d * ((A.product B).filter (fun ij => M ij.1 ij.2 ≠ v)).card ≤ A.card * B.card ∧
        R.card * D.card ≤ 2 * k * (A.card * B.card)) : (∀ (x1 x2 : ℕ) (x3 : Matrix (Fin x1) (Fin x2) ℝ), (0 : ℕ) < x1 → (0 : ℕ) < x2 → (∀ (x6 : Fin x1) (x7 : Fin x2), x3 x6 x7 = (0 : ℝ) ∨ x3 x6 x7 = (1 : ℝ)) → (1 : ℕ) ≤ x3.rank → x3.rank ^ (2 : ℕ) < (Set.range x3).ncard → x3.rank ^ (2 : ℕ) < (Set.range x3.transpose).ncard → Real.rpow (2 : ℝ) ((300 : ℝ) * (↑x3.rank : ℝ).rpow (49999 / 100000 : ℝ)) < (↑(Set.range x3).ncard : ℝ) → Even x1 → ∃ (x12 : Finset (Fin x1)) (x13 : Finset (Fin x2)) (x14 : ℝ), (x14 = (0 : ℝ) ∨ x14 = (1 : ℝ)) ∧ (4 : ℕ) * (x3.rank + (1 : ℕ)) * {x15 ∈ x12.product x13 | x3 x15.1 x15.2 ≠ x14}.card ≤ x12.card * x13.card ∧ (↑x1 : ℝ) * (↑x2 : ℝ) ≤ (↑x12.card : ℝ) * (↑x13.card : ℝ) * Real.rpow (2 : ℝ) ((301 : ℝ) * (↑x3.rank : ℝ).rpow (49999 / 100000 : ℝ))) := by
  intro m n M hm hn hBool hr hRows hCols hLarge hEven
  obtain ⟨k, hk, R, D, centre, label, hCentre, hError, hBudget⟩ :=
    hCover m n M hm hn hBool hr hRows hCols hLarge hEven
  obtain ⟨A, B, v, _, _, hv, hErr, hArea⟩ :=
    hExtract m n k (4 * (M.rank + 1)) M R D centre label hk hCentre hError
  refine ⟨A, B, v, hv, hErr, ?_⟩
  let t : ℝ := Real.rpow (M.rank : ℝ) (49999 / 100000 : ℝ)
  have ht : 1 ≤ t := Real.one_le_rpow (by exact_mod_cast hr) (by norm_num)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hAreaR : (R.card : ℝ) * D.card ≤ 2 * k * ((A.card : ℝ) * B.card) := by
    exact_mod_cast hArea
  have hBudgetR : (m : ℝ) * n * k ≤ (R.card : ℝ) * D.card * Real.rpow 2 (300 * t) :=
    hBudget
  have hCancel : ((m : ℝ) * n) * k ≤
      (2 * ((A.card : ℝ) * B.card) * Real.rpow 2 (300 * t)) * k := by
    calc
      ((m : ℝ) * n) * k ≤ (R.card : ℝ) * D.card * Real.rpow 2 (300 * t) := hBudgetR
      _ ≤ (2 * k * ((A.card : ℝ) * B.card)) * Real.rpow 2 (300 * t) :=
        mul_le_mul_of_nonneg_right hAreaR (Real.rpow_nonneg (by norm_num) _)
      _ = (2 * ((A.card : ℝ) * B.card) * Real.rpow 2 (300 * t)) * k := by ring
  have hBase : (m : ℝ) * n ≤ 2 * ((A.card : ℝ) * B.card) * Real.rpow 2 (300 * t) :=
    (mul_le_mul_iff_left₀ hkR).mp (by simpa only [mul_comm] using hCancel)
  have hPow : (2 : ℝ) * Real.rpow 2 (300 * t) ≤ Real.rpow 2 (301 * t) := by
    calc
      (2 : ℝ) * Real.rpow 2 (300 * t) = Real.rpow 2 (1 + 300 * t) := by
        change (2 : ℝ) * (2 : ℝ) ^ (300 * t) = (2 : ℝ) ^ ((1 : ℝ) + 300 * t)
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        norm_num
      _ ≤ Real.rpow 2 (301 * t) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  calc
    (m : ℝ) * n ≤ 2 * ((A.card : ℝ) * B.card) * Real.rpow 2 (300 * t) := hBase
    _ = ((A.card : ℝ) * B.card) * (2 * Real.rpow 2 (300 * t)) := by ring
    _ ≤ ((A.card : ℝ) * B.card) * Real.rpow 2 (301 * t) :=
      mul_le_mul_of_nonneg_left hPow (by positivity)

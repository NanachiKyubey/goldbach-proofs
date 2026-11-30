import Mathlib

-- child 1 zh: 任意实矩阵取补 1 - M 后，其秩与原矩阵的秩相差至多 1。
-- child 1 en: Complementing a real matrix to 1 - M changes its rank by at most 1.
-- child 2 zh: 在秩至少 999 且 1 元素密度不超过 1/2 的稀疏布尔矩阵情形下建立单色矩形下界。
-- child 2 en: Establish the monochromatic rectangle bound for sparse Boolean matrices of rank at least 999 with density of ones at most 1/2.

theorem Conjectures.Cuts.Cutf73d44d398ea6ad8d911519e
    (h₁ : ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
      (Matrix.of fun (i : Fin m) (j : Fin n) => (1 : ℝ) - M i j).rank ≤ M.rank + 1 ∧
      M.rank ≤ (Matrix.of fun (i : Fin m) (j : Fin n) => (1 : ℝ) - M i j).rank + 1)
    (h₂ : ∃ (C : ℝ), (0 : ℝ) < C ∧
      ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
        (0 : ℕ) < m → (1000 : ℕ) < m → (0 : ℕ) < n →
        (∀ (i : Fin m) (j : Fin n), M i j = (0 : ℝ) ∨ M i j = (1 : ℝ)) →
        (999 : ℕ) ≤ M.rank →
        (∑ i : Fin m, ∑ j : Fin n, M i j) ≤ (m : ℝ) * (n : ℝ) / 2 →
        ∃ (A : Finset (Fin m)) (B : Finset (Fin n)) (v : ℝ),
          (∀ i ∈ A, ∀ j ∈ B, M i j = v) ∧
          (m : ℝ) * (n : ℝ) ≤
            (A.card : ℝ) * (B.card : ℝ) *
              Real.rpow (2 : ℝ) (C * (M.rank : ℝ).rpow (49999 / 100000 : ℝ))) : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x8 : Fin x2) (x9 : Fin x3), x4 x8 x9 = (0 : ℝ) ∨ x4 x8 x9 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → (1000 : ℕ) ≤ x4.rank → ∃ (x11 : Finset (Fin x2)) (x12 : Finset (Fin x3)) (x13 : ℝ), (∀ x14 ∈ x11, ∀ x16 ∈ x12, x4 x14 x16 = x13) ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x11.card : ℝ) * (↑x12.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ))) := by
  rcases h₂ with ⟨C₀, hC₀, hsparse⟩
  refine ⟨2 * C₀, by linarith, ?_⟩
  intro m n M hm hm1000 hn hbool hr1 hr1000
  by_cases hsp : (∑ i : Fin m, ∑ j : Fin n, M i j) ≤ (m : ℝ) * (n : ℝ) / 2
  · obtain ⟨A, B, v, hmono, harea⟩ := hsparse m n M hm hm1000 hn hbool (by omega) hsp
    refine ⟨A, B, v, hmono, harea.trans ?_⟩
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · let M' : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => (1 : ℝ) - M i j
    have hbool' : ∀ i j, M' i j = 0 ∨ M' i j = 1 := by
      intro i j
      rcases hbool i j with h | h
      · right
        simp [M', h]
      · left
        simp [M', h]
    obtain ⟨hr_up, hr_lo⟩ := h₁ m n M
    change M'.rank ≤ M.rank + 1 at hr_up
    change M.rank ≤ M'.rank + 1 at hr_lo
    have hr'999 : 999 ≤ M'.rank := by omega
    have hr'_le : M'.rank ≤ 2 * M.rank := by omega
    have hsum_add :
        (∑ i : Fin m, ∑ j : Fin n, M i j) + (∑ i : Fin m, ∑ j : Fin n, M' i j) =
          (m : ℝ) * (n : ℝ) := by
      calc
        (∑ i : Fin m, ∑ j : Fin n, M i j) + (∑ i : Fin m, ∑ j : Fin n, M' i j) =
            ∑ i : Fin m, ∑ j : Fin n, (M i j + M' i j) := by
              simp only [← Finset.sum_add_distrib]
        _ = ∑ _i : Fin m, ∑ _j : Fin n, (1 : ℝ) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              simp [M']
        _ = (m : ℝ) * (n : ℝ) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hsp' : (∑ i : Fin m, ∑ j : Fin n, M' i j) ≤ (m : ℝ) * (n : ℝ) / 2 := by
      linarith [lt_of_not_ge hsp]
    obtain ⟨A, B, v, hmono', harea'⟩ := hsparse m n M' hm hm1000 hn hbool' hr'999 hsp'
    refine ⟨A, B, 1 - v, ?_, harea'.trans ?_⟩
    · intro i hi j hj
      have h := hmono' i hi j hj
      dsimp only [M', Matrix.of_apply] at h
      linarith
    · have hr_cast : (M'.rank : ℝ) ≤ 2 * (M.rank : ℝ) := by exact_mod_cast hr'_le
      have h2a : (2 : ℝ) ^ (49999 / 100000 : ℝ) ≤ 2 := by
        calc
          (2 : ℝ) ^ (49999 / 100000 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      have hrpow_le :
          (M'.rank : ℝ).rpow (49999 / 100000 : ℝ) ≤
            2 * (M.rank : ℝ).rpow (49999 / 100000 : ℝ) := by
        calc
          (M'.rank : ℝ) ^ (49999 / 100000 : ℝ) ≤
              (2 * (M.rank : ℝ)) ^ (49999 / 100000 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hr_cast (by norm_num)
          _ = (2 : ℝ) ^ (49999 / 100000 : ℝ) * (M.rank : ℝ) ^ (49999 / 100000 : ℝ) :=
            Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
          _ ≤ 2 * (M.rank : ℝ) ^ (49999 / 100000 : ℝ) :=
            mul_le_mul_of_nonneg_right h2a (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      have hexponent :
          C₀ * (M'.rank : ℝ).rpow (49999 / 100000 : ℝ) ≤
            (2 * C₀) * (M.rank : ℝ).rpow (49999 / 100000 : ℝ) := by
        simpa only [mul_left_comm C₀ (2 : ℝ), ← mul_assoc] using
          mul_le_mul_of_nonneg_left hrpow_le hC₀.le
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexponent)
        (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

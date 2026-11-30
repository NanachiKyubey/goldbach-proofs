import Mathlib

-- child 1 zh: 任意实布尔矩阵 M 的补矩阵 M' = 1 - M 仍为实布尔矩阵，两者的 1 的总和之和为 mn，且秩相差至多 1。
-- child 1 en: The complement M' = 1 - M of any real Boolean matrix M is Boolean, the sums of entries of M and M' add up to mn, and their ranks differ by at most 1.
-- child 2 zh: 在行数与列数均大于 1000、m ≤ n、秩大于 99 且 1 的密度至多为 1/2 的稀疏高秩布尔矩阵情形下建立精确单色矩形下界。
-- child 2 en: Establish the exact monochromatic rectangle bound for sparse high-rank Boolean matrices with 1000 < m ≤ n, rank > 99, and density of ones at most 1/2.

theorem Conjectures.Cuts.Cut51eec1f1a114ca6236193b21
    (h₁ : ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
      (∀ (i : Fin m) (j : Fin n), M i j = (0 : ℝ) ∨ M i j = (1 : ℝ)) →
      let M' : Matrix (Fin m) (Fin n) ℝ := Matrix.of (fun i j => (1 : ℝ) - M i j)
      (∀ (i : Fin m) (j : Fin n), M' i j = (0 : ℝ) ∨ M' i j = (1 : ℝ)) ∧
      M.rank ≤ M'.rank + (1 : ℕ) ∧
      M'.rank ≤ M.rank + (1 : ℕ) ∧
      (∑ i : Fin m, ∑ j : Fin n, M i j) + (∑ i : Fin m, ∑ j : Fin n, M' i j) = (m : ℝ) * (n : ℝ))
    (h₂ : ∃ (C : ℝ), (0 : ℝ) < C ∧ ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
      (0 : ℕ) < m → (1000 : ℕ) < m → (0 : ℕ) < n → (1000 : ℕ) < n → m ≤ n →
      (∀ (i : Fin m) (j : Fin n), M i j = (0 : ℝ) ∨ M i j = (1 : ℝ)) →
      (99 : ℕ) < M.rank →
      (∑ i : Fin m, ∑ j : Fin n, M i j) ≤ (m : ℝ) * (n : ℝ) / (2 : ℝ) →
      ∃ (A : Finset (Fin m)) (B : Finset (Fin n)) (v : ℝ),
        (∀ i ∈ A, ∀ j ∈ B, M i j = v) ∧
        (m : ℝ) * (n : ℝ) ≤
          (A.card : ℝ) * (B.card : ℝ) * Real.rpow (2 : ℝ) (C * (M.rank : ℝ).rpow (49999 / 100000 : ℝ))) : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → (0 : ℕ) < x3 → (1000 : ℕ) < x3 → x2 ≤ x3 → (∀ (x10 : Fin x2) (x11 : Fin x3), x4 x10 x11 = (0 : ℝ) ∨ x4 x10 x11 = (1 : ℝ)) → (100 : ℕ) < x4.rank → ∃ (x12 : Finset (Fin x2)) (x13 : Finset (Fin x3)) (x14 : ℝ), (∀ x15 ∈ x12, ∀ x17 ∈ x13, x4 x15 x17 = x14) ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x12.card : ℝ) * (↑x13.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ))) := by
  rcases h₂ with ⟨C, hC, hsparse⟩
  refine ⟨2 * C, by linarith, ?_⟩
  intro m n M hm hm1000 hn hn1000 hmn hbool hr
  by_cases hsp : (∑ i : Fin m, ∑ j : Fin n, M i j) ≤ (m : ℝ) * (n : ℝ) / 2
  · obtain ⟨A, B, v, hmono, harea⟩ := hsparse m n M hm hm1000 hn hn1000 hmn hbool (by omega) hsp
    refine ⟨A, B, v, hmono, harea.trans ?_⟩
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · let M' : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => (1 : ℝ) - M i j
    obtain ⟨hbool', hr_lo, hr_up, hsum⟩ := h₁ m n M hbool
    change M.rank ≤ M'.rank + 1 at hr_lo
    change M'.rank ≤ M.rank + 1 at hr_up
    change (∑ i : Fin m, ∑ j : Fin n, M i j) +
      (∑ i : Fin m, ∑ j : Fin n, M' i j) = (m : ℝ) * (n : ℝ) at hsum
    have hr' : 99 < M'.rank := by omega
    have hr'_le : M'.rank ≤ 2 * M.rank := by omega
    have hsp' : (∑ i : Fin m, ∑ j : Fin n, M' i j) ≤ (m : ℝ) * (n : ℝ) / 2 := by
      linarith only [hsum, lt_of_not_ge hsp]
    obtain ⟨A, B, v, hmono', harea'⟩ := hsparse m n M' hm hm1000 hn hn1000 hmn hbool' hr' hsp'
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
          C * (M'.rank : ℝ).rpow (49999 / 100000 : ℝ) ≤
            (2 * C) * (M.rank : ℝ).rpow (49999 / 100000 : ℝ) := by
        simpa only [mul_left_comm C (2 : ℝ), ← mul_assoc] using
          mul_le_mul_of_nonneg_left hrpow_le hC.le
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexponent)
        (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

import Mathlib

-- child 1 zh: 当常数 C ≥ 101 时，任意满足 1000 < m ≤ n 且 1 ≤ rank(M) ≤ 100 的实布尔矩阵均存在满足目标面积下界的精确单色矩形。
-- child 1 en: For every constant C ≥ 101, every Boolean matrix with 1000 < m ≤ n and 1 ≤ rank(M) ≤ 100 contains an exact monochromatic rectangle meeting the target area lower bound.
-- child 2 zh: 在行数与列数均大于 1000、m ≤ n 且 rank(M) > 100 的高秩布尔矩阵情形下建立精确单色矩形下界。
-- child 2 en: Establish the exact monochromatic rectangle bound for high-rank Boolean matrices with 1000 < m ≤ n and rank(M) > 100.

theorem Conjectures.Cuts.Cut0232a4e90f3162ed02cde8e3
    (h₁ : ∀ (C : ℝ), (101 : ℝ) ≤ C → ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
      (0 : ℕ) < m → (1000 : ℕ) < m → (0 : ℕ) < n → (1000 : ℕ) < n → m ≤ n →
      (∀ (i : Fin m) (j : Fin n), M i j = (0 : ℝ) ∨ M i j = (1 : ℝ)) →
      (1 : ℕ) ≤ M.rank → M.rank ≤ (100 : ℕ) →
      ∃ (A : Finset (Fin m)) (B : Finset (Fin n)) (v : ℝ),
        (∀ i ∈ A, ∀ j ∈ B, M i j = v) ∧
        (m : ℝ) * (n : ℝ) ≤
          (A.card : ℝ) * (B.card : ℝ) * Real.rpow (2 : ℝ) (C * (M.rank : ℝ).rpow (49999 / 100000 : ℝ)))
    (h₂ : ∃ (C : ℝ), (0 : ℝ) < C ∧ ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
      (0 : ℕ) < m → (1000 : ℕ) < m → (0 : ℕ) < n → (1000 : ℕ) < n → m ≤ n →
      (∀ (i : Fin m) (j : Fin n), M i j = (0 : ℝ) ∨ M i j = (1 : ℝ)) →
      (100 : ℕ) < M.rank →
      ∃ (A : Finset (Fin m)) (B : Finset (Fin n)) (v : ℝ),
        (∀ i ∈ A, ∀ j ∈ B, M i j = v) ∧
        (m : ℝ) * (n : ℝ) ≤
          (A.card : ℝ) * (B.card : ℝ) * Real.rpow (2 : ℝ) (C * (M.rank : ℝ).rpow (49999 / 100000 : ℝ))) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → (0 : ℕ) < x3 → (1000 : ℕ) < x3 → x2 ≤ x3 → (∀ (x10 : Fin x2) (x11 : Fin x3), x4 x10 x11 = (0 : ℝ) ∨ x4 x10 x11 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → ∃ (x12 : Finset (Fin x2)) (x13 : Finset (Fin x3)) (x14 : ℝ), (∀ x15 ∈ x12, ∀ x17 ∈ x13, x4 x15 x17 = x14) ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x12.card : ℝ) * (↑x13.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ))) := by
  rcases h₂ with ⟨C, hC, hhi⟩
  refine ⟨max C 101, lt_of_lt_of_le hC (le_max_left C 101), ?_⟩
  intro m n M hm hm1000 hn hn1000 hmn hbool hr1
  by_cases hlow : M.rank ≤ 100
  · exact h₁ (max C 101) (le_max_right C 101) m n M hm hm1000 hn hn1000 hmn hbool hr1 hlow
  · have hgt : 100 < M.rank := Nat.lt_of_not_ge hlow
    obtain ⟨A, B, v, hmono, harea⟩ := hhi m n M hm hm1000 hn hn1000 hmn hbool hgt
    refine ⟨A, B, v, hmono, le_trans harea ?_⟩
    have hexp : C * (M.rank : ℝ).rpow (49999 / 100000 : ℝ) ≤
        max C 101 * (M.rank : ℝ).rpow (49999 / 100000 : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left C 101) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hpow : Real.rpow (2 : ℝ) (C * (M.rank : ℝ).rpow (49999 / 100000 : ℝ)) ≤
        Real.rpow (2 : ℝ) (max C 101 * (M.rank : ℝ).rpow (49999 / 100000 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    exact mul_le_mul_of_nonneg_left hpow (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

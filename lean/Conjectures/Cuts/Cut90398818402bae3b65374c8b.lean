import Mathlib

-- child 1 zh: 当常数 C ≥ 501 时，任意满足 1000 < m ≤ n、99 < rank(M) ≤ 500 且 1 密度不超过 1/2 的布尔矩阵均满足目标单色矩形下界。
-- child 1 en: For every constant C ≥ 501, every sparse Boolean matrix with 1000 < m ≤ n, 99 < rank(M) ≤ 500, and density of ones at most 1/2 satisfies the exact monochromatic rectangle bound.
-- child 2 zh: 在行数与列数均大于 1000、m ≤ n、秩大于 500 且 1 密度不超过 1/2 的高秩稀疏布尔矩阵情形下建立精确单色矩形下界。
-- child 2 en: Establish the exact monochromatic rectangle bound for sparse very-high-rank Boolean matrices with 1000 < m ≤ n, rank(M) > 500, and density of ones at most 1/2.

theorem Conjectures.Cuts.Cut90398818402bae3b65374c8b
  (h₁ : ∀ (C : ℝ), (501 : ℝ) ≤ C → ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
    (0 : ℕ) < m → (1000 : ℕ) < m → (0 : ℕ) < n → (1000 : ℕ) < n → m ≤ n →
    (∀ (i : Fin m) (j : Fin n), M i j = (0 : ℝ) ∨ M i j = (1 : ℝ)) →
    (99 : ℕ) < M.rank → M.rank ≤ (500 : ℕ) →
    (∑ i : Fin m, ∑ j : Fin n, M i j) ≤ (m : ℝ) * (n : ℝ) / (2 : ℝ) →
    ∃ (A : Finset (Fin m)) (B : Finset (Fin n)) (v : ℝ),
      (∀ i ∈ A, ∀ j ∈ B, M i j = v) ∧
      (m : ℝ) * (n : ℝ) ≤
        (A.card : ℝ) * (B.card : ℝ) * Real.rpow (2 : ℝ) (C * (M.rank : ℝ).rpow (49999 / 100000 : ℝ)))
  (h₂ : ∃ (C : ℝ), (0 : ℝ) < C ∧ ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
    (0 : ℕ) < m → (1000 : ℕ) < m → (0 : ℕ) < n → (1000 : ℕ) < n → m ≤ n →
    (∀ (i : Fin m) (j : Fin n), M i j = (0 : ℝ) ∨ M i j = (1 : ℝ)) →
    (500 : ℕ) < M.rank →
    (∑ i : Fin m, ∑ j : Fin n, M i j) ≤ (m : ℝ) * (n : ℝ) / (2 : ℝ) →
    ∃ (A : Finset (Fin m)) (B : Finset (Fin n)) (v : ℝ),
      (∀ i ∈ A, ∀ j ∈ B, M i j = v) ∧
      (m : ℝ) * (n : ℝ) ≤
        (A.card : ℝ) * (B.card : ℝ) * Real.rpow (2 : ℝ) (C * (M.rank : ℝ).rpow (49999 / 100000 : ℝ))) : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → (0 : ℕ) < x3 → (1000 : ℕ) < x3 → x2 ≤ x3 → (∀ (x10 : Fin x2) (x11 : Fin x3), x4 x10 x11 = (0 : ℝ) ∨ x4 x10 x11 = (1 : ℝ)) → (99 : ℕ) < x4.rank → ∑ x12 : Fin x2, ∑ x13 : Fin x3, x4 x12 x13 ≤ (↑x2 : ℝ) * (↑x3 : ℝ) / (2 : ℝ) → ∃ (x13 : Finset (Fin x2)) (x14 : Finset (Fin x3)) (x15 : ℝ), (∀ x16 ∈ x13, ∀ x18 ∈ x14, x4 x16 x18 = x15) ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x13.card : ℝ) * (↑x14.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ))) := by
  rcases h₂ with ⟨C, hC, hhi⟩
  refine ⟨max C 501, lt_of_lt_of_le hC (le_max_left C 501), ?_⟩
  intro m n M hm hm1000 hn hn1000 hmn hbool hr99 hsp
  by_cases hmed : M.rank ≤ 500
  · exact h₁ (max C 501) (le_max_right C 501) m n M hm hm1000 hn hn1000 hmn hbool hr99 hmed hsp
  · have hgt : 500 < M.rank := Nat.lt_of_not_ge hmed
    obtain ⟨A, B, v, hmono, harea⟩ := hhi m n M hm hm1000 hn hn1000 hmn hbool hgt hsp
    refine ⟨A, B, v, hmono, le_trans harea ?_⟩
    have hexp : C * (M.rank : ℝ).rpow (49999 / 100000 : ℝ) ≤
        max C 501 * (M.rank : ℝ).rpow (49999 / 100000 : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left C 501) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hpow : Real.rpow (2 : ℝ) (C * (M.rank : ℝ).rpow (49999 / 100000 : ℝ)) ≤
        Real.rpow (2 : ℝ) (max C 501 * (M.rank : ℝ).rpow (49999 / 100000 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    exact mul_le_mul_of_nonneg_left hpow (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

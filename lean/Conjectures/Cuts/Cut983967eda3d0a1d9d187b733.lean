import Mathlib

-- child 1 zh: 当布尔矩阵列数不超过 1000 时，取单列多数色子矩形即可以常数 11 满足近似单色矩形下界。
-- child 1 en: When a Boolean matrix has at most 1000 columns, a single-column majority monochromatic rectangle satisfies the bound with constant at least 11.
-- child 2 zh: 在行数与列数均大于 1000 的布尔矩阵情形下建立近似单色矩形下界。
-- child 2 en: Establish the almost-monochromatic rectangle bound for Boolean matrices with both more than 1000 rows and more than 1000 columns.

theorem Conjectures.Cuts.Cut983967eda3d0a1d9d187b733
    (h₁ : ∀ (C : ℝ), (11 : ℝ) ≤ C →
      ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
        (0 : ℕ) < m → (0 : ℕ) < n → n ≤ (1000 : ℕ) →
        (∀ (i : Fin m) (j : Fin n), M i j = (0 : ℝ) ∨ M i j = (1 : ℝ)) →
        (1 : ℕ) ≤ M.rank →
      ∃ (A : Finset (Fin m)) (B : Finset (Fin n)) (v : ℝ),
        (v = (0 : ℝ) ∨ v = (1 : ℝ)) ∧
        (4 : ℕ) * (M.rank + (1 : ℕ)) * {p ∈ A.product B | M p.1 p.2 ≠ v}.card ≤
          A.card * B.card ∧
        (m : ℝ) * (n : ℝ) ≤
          (A.card : ℝ) * (B.card : ℝ) *
            Real.rpow (2 : ℝ) (C * (M.rank : ℝ).rpow (49999 / 100000 : ℝ)))
    (h₂ : ∃ (C : ℝ), (0 : ℝ) < C ∧
      ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
        (0 : ℕ) < m → (1000 : ℕ) < m → (0 : ℕ) < n → (1000 : ℕ) < n →
        (∀ (i : Fin m) (j : Fin n), M i j = (0 : ℝ) ∨ M i j = (1 : ℝ)) →
        (1 : ℕ) ≤ M.rank →
      ∃ (A : Finset (Fin m)) (B : Finset (Fin n)) (v : ℝ),
        (v = (0 : ℝ) ∨ v = (1 : ℝ)) ∧
        (4 : ℕ) * (M.rank + (1 : ℕ)) * {p ∈ A.product B | M p.1 p.2 ≠ v}.card ≤
          A.card * B.card ∧
        (m : ℝ) * (n : ℝ) ≤
          (A.card : ℝ) * (B.card : ℝ) *
            Real.rpow (2 : ℝ) (C * (M.rank : ℝ).rpow (49999 / 100000 : ℝ))) : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x8 : Fin x2) (x9 : Fin x3), x4 x8 x9 = (0 : ℝ) ∨ x4 x8 x9 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → ∃ (x10 : Finset (Fin x2)) (x11 : Finset (Fin x3)) (x12 : ℝ), (x12 = (0 : ℝ) ∨ x12 = (1 : ℝ)) ∧ (4 : ℕ) * (x4.rank + (1 : ℕ)) * {x13 ∈ x10.product x11 | x4 x13.1 x13.2 ≠ x12}.card ≤ x10.card * x11.card ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x10.card : ℝ) * (↑x11.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ))) := by
  rcases h₂ with ⟨C₀, hC₀, hbig⟩
  refine ⟨max C₀ 11, lt_of_lt_of_le hC₀ (le_max_left C₀ 11), ?_⟩
  intro m n M hm hm1000 hn hbool hrank
  by_cases hn1000 : (1000 : ℕ) < n
  · obtain ⟨A, B, v, hv, herr, harea⟩ := hbig m n M hm hm1000 hn hn1000 hbool hrank
    refine ⟨A, B, v, hv, herr, le_trans harea ?_⟩
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg A.card) (Nat.cast_nonneg B.card))
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    exact mul_le_mul_of_nonneg_right (le_max_left C₀ 11)
      (Real.rpow_nonneg (Nat.cast_nonneg M.rank) _)
  · exact h₁ (max C₀ 11) (le_max_right C₀ 11) m n M hm hn
      (Nat.le_of_not_gt hn1000) hbool hrank

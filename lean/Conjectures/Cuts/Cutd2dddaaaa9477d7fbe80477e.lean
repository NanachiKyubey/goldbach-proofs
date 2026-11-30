import Mathlib

-- child 1 zh: 秩为 1 的布尔矩阵必包含面积至少为总面积 1/4 的精确单色矩形，从而对所有 C ≥ 2 满足下界。
-- child 1 en: Every rank-1 Boolean matrix contains an exact monochromatic rectangle of area at least mn/4, satisfying the bound for every constant C ≥ 2.
-- child 2 zh: 在满足 1000 < m ≤ n 且秩至少为 2 的布尔矩阵情形下建立精确单色矩形下界。
-- child 2 en: Establish the exact monochromatic rectangle bound for Boolean matrices with 1000 < m ≤ n and rank at least 2.

theorem Conjectures.Cuts.Cutd2dddaaaa9477d7fbe80477e
    (h₁ : ∀ (C : ℝ), (2 : ℝ) ≤ C →
      ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
        (0 : ℕ) < m → (0 : ℕ) < n →
        (∀ (i : Fin m) (j : Fin n), M i j = (0 : ℝ) ∨ M i j = (1 : ℝ)) →
        M.rank = (1 : ℕ) →
        ∃ (A : Finset (Fin m)) (B : Finset (Fin n)) (v : ℝ),
          (∀ i ∈ A, ∀ j ∈ B, M i j = v) ∧
          (m : ℝ) * (n : ℝ) ≤
            (A.card : ℝ) * (B.card : ℝ) *
              Real.rpow (2 : ℝ) (C * (M.rank : ℝ).rpow (49999 / 100000 : ℝ)))
    (h₂ : ∃ (C : ℝ), (0 : ℝ) < C ∧
      ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
        (0 : ℕ) < m → (1000 : ℕ) < m → (0 : ℕ) < n → (1000 : ℕ) < n → m ≤ n →
        (∀ (i : Fin m) (j : Fin n), M i j = (0 : ℝ) ∨ M i j = (1 : ℝ)) →
        (2 : ℕ) ≤ M.rank →
        ∃ (A : Finset (Fin m)) (B : Finset (Fin n)) (v : ℝ),
          (∀ i ∈ A, ∀ j ∈ B, M i j = v) ∧
          (m : ℝ) * (n : ℝ) ≤
            (A.card : ℝ) * (B.card : ℝ) *
              Real.rpow (2 : ℝ) (C * (M.rank : ℝ).rpow (49999 / 100000 : ℝ))) : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → (0 : ℕ) < x3 → (1000 : ℕ) < x3 → x2 ≤ x3 → (∀ (x10 : Fin x2) (x11 : Fin x3), x4 x10 x11 = (0 : ℝ) ∨ x4 x10 x11 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → ∃ (x12 : Finset (Fin x2)) (x13 : Finset (Fin x3)) (x14 : ℝ), (∀ x15 ∈ x12, ∀ x17 ∈ x13, x4 x15 x17 = x14) ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x12.card : ℝ) * (↑x13.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ))) := by
  rcases h₂ with ⟨C₀, hC₀, hhigh⟩
  refine ⟨max C₀ 2, lt_of_lt_of_le hC₀ (le_max_left C₀ 2), ?_⟩
  intro m n M hm hm1000 hn hn1000 hmn hbool hrank
  by_cases hr2 : (2 : ℕ) ≤ M.rank
  · obtain ⟨A, B, v, hmono, harea⟩ := hhigh m n M hm hm1000 hn hn1000 hmn hbool hr2
    refine ⟨A, B, v, hmono, le_trans harea ?_⟩
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg A.card) (Nat.cast_nonneg B.card))
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    exact mul_le_mul_of_nonneg_right (le_max_left C₀ 2)
      (Real.rpow_nonneg (Nat.cast_nonneg M.rank) _)
  · exact h₁ (max C₀ 2) (le_max_right C₀ 2) m n M hm hn hbool (by omega)

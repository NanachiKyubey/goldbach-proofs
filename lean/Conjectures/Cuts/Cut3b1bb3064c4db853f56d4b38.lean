import Mathlib

-- child 1 zh: 布尔矩阵转置保持秩与精确单色矩形面积比，可将矩形存在性从转置矩阵传回原矩阵。
-- child 1 en: Transposing a Boolean matrix preserves rank and exact monochromatic-rectangle area ratios, transferring existence from the transpose back to M.
-- child 2 zh: 在行数与列数均大于 1000 且满足 m ≤ n 的布尔矩阵情形下建立精确单色矩形下界。
-- child 2 en: Establish the exact monochromatic rectangle bound for Boolean matrices with 1000 < m ≤ n.

theorem Conjectures.Cuts.Cut3b1bb3064c4db853f56d4b38
    (h₁ : ∀ (C : ℝ) (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
      (∀ (i : Fin m) (j : Fin n), M i j = (0 : ℝ) ∨ M i j = (1 : ℝ)) →
      (1 : ℕ) ≤ M.rank →
      (∀ (N : Matrix (Fin n) (Fin m) ℝ),
        (∀ (i : Fin n) (j : Fin m), N i j = (0 : ℝ) ∨ N i j = (1 : ℝ)) →
        (1 : ℕ) ≤ N.rank →
        N.rank = M.rank →
        ∃ (A : Finset (Fin n)) (B : Finset (Fin m)) (v : ℝ),
          (∀ i ∈ A, ∀ j ∈ B, N i j = v) ∧
          (n : ℝ) * (m : ℝ) ≤
            (A.card : ℝ) * (B.card : ℝ) *
              Real.rpow (2 : ℝ) (C * (N.rank : ℝ).rpow (49999 / 100000 : ℝ))) →
      ∃ (A : Finset (Fin m)) (B : Finset (Fin n)) (v : ℝ),
        (∀ i ∈ A, ∀ j ∈ B, M i j = v) ∧
        (m : ℝ) * (n : ℝ) ≤
          (A.card : ℝ) * (B.card : ℝ) *
            Real.rpow (2 : ℝ) (C * (M.rank : ℝ).rpow (49999 / 100000 : ℝ)))
    (h₂ : ∃ (C : ℝ), (0 : ℝ) < C ∧
      ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
        (0 : ℕ) < m → (1000 : ℕ) < m → (0 : ℕ) < n → (1000 : ℕ) < n → m ≤ n →
        (∀ (i : Fin m) (j : Fin n), M i j = (0 : ℝ) ∨ M i j = (1 : ℝ)) →
        (1 : ℕ) ≤ M.rank →
        ∃ (A : Finset (Fin m)) (B : Finset (Fin n)) (v : ℝ),
          (∀ i ∈ A, ∀ j ∈ B, M i j = v) ∧
          (m : ℝ) * (n : ℝ) ≤
            (A.card : ℝ) * (B.card : ℝ) *
              Real.rpow (2 : ℝ) (C * (M.rank : ℝ).rpow (49999 / 100000 : ℝ))) : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → (0 : ℕ) < x3 → (1000 : ℕ) < x3 → (∀ (x9 : Fin x2) (x10 : Fin x3), x4 x9 x10 = (0 : ℝ) ∨ x4 x9 x10 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → ∃ (x11 : Finset (Fin x2)) (x12 : Finset (Fin x3)) (x13 : ℝ), (∀ x14 ∈ x11, ∀ x16 ∈ x12, x4 x14 x16 = x13) ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x11.card : ℝ) * (↑x12.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ))) := by
  rcases h₂ with ⟨C, hC, hrect⟩
  refine ⟨C, hC, fun m n M hm hm1000 hn hn1000 hbool hrank => ?_⟩
  by_cases hmn : m ≤ n
  · exact hrect m n M hm hm1000 hn hn1000 hmn hbool hrank
  · exact h₁ C m n M hbool hrank
      (fun N hNbool hNrank _ => hrect n m N hn hn1000 hm hm1000 (Nat.le_of_not_ge hmn) hNbool hNrank)

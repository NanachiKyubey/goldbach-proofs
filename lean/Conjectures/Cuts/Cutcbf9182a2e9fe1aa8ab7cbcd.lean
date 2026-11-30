import Mathlib

-- child 1 zh: 布尔矩阵转置保持秩与单色矩形面积比，从而可将单色矩形存在性从转置矩阵传回原矩阵。
-- child 1 en: Transposing a Boolean matrix preserves rank and monochromatic-rectangle area ratios, transferring existence from the transpose back to the matrix.
-- child 2 zh: 在维数满足 m ≤ n 且均不超过 2^R 的无权布尔矩阵核心情形下建立单色矩形下界。
-- child 2 en: Establish the unweighted Boolean matrix monochromatic-rectangle core under the aspect-ratio normalization m ≤ n.

theorem Conjectures.Cuts.Cutcbf9182a2e9fe1aa8ab7cbcd
    (h₁ : ∀ (C : ℝ) (R m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
      (∀ i j, M i j = (0 : ℝ) ∨ M i j = (1 : ℝ)) →
      M.rank ≤ R →
      (∀ (N : Matrix (Fin n) (Fin m) ℝ),
        (∀ i j, N i j = (0 : ℝ) ∨ N i j = (1 : ℝ)) →
        N.rank ≤ R →
        ∃ (A : Finset (Fin n)) (B : Finset (Fin m)) (v : ℝ),
          (∀ i ∈ A, ∀ j ∈ B, N i j = v) ∧
          (n : ℝ) * (m : ℝ) ≤
            (A.card : ℝ) * (B.card : ℝ) *
              Real.rpow (2 : ℝ) (C * (R : ℝ).rpow (49999 / 100000 : ℝ))) →
      ∃ (A : Finset (Fin m)) (B : Finset (Fin n)) (v : ℝ),
        (∀ i ∈ A, ∀ j ∈ B, M i j = v) ∧
        (m : ℝ) * (n : ℝ) ≤
          (A.card : ℝ) * (B.card : ℝ) *
            Real.rpow (2 : ℝ) (C * (R : ℝ).rpow (49999 / 100000 : ℝ)))
    (h₂ : ∃ (C : ℝ), (0 : ℝ) < C ∧
      ∀ (R m n : ℕ), (1000 : ℕ) ≤ R → (0 : ℕ) < m → (0 : ℕ) < n →
        m ≤ (2 : ℕ) ^ R → n ≤ (2 : ℕ) ^ R → m ≤ n →
        ∀ (M : Matrix (Fin m) (Fin n) ℝ),
          (∀ i j, M i j = (0 : ℝ) ∨ M i j = (1 : ℝ)) →
          M.rank ≤ R →
          ∃ (A : Finset (Fin m)) (B : Finset (Fin n)) (v : ℝ),
            (∀ i ∈ A, ∀ j ∈ B, M i j = v) ∧
            (m : ℝ) * (n : ℝ) ≤
              (A.card : ℝ) * (B.card : ℝ) *
                Real.rpow (2 : ℝ) (C * (R : ℝ).rpow (49999 / 100000 : ℝ))) : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 x4 : ℕ), (1000 : ℕ) ≤ x2 → (0 : ℕ) < x3 → (0 : ℕ) < x4 → x3 ≤ (2 : ℕ) ^ x2 → x4 ≤ (2 : ℕ) ^ x2 → ∀ (x10 : Matrix (Fin x3) (Fin x4) ℝ), (∀ (x11 : Fin x3) (x12 : Fin x4), x10 x11 x12 = (0 : ℝ) ∨ x10 x11 x12 = (1 : ℝ)) → x10.rank ≤ x2 → ∃ (x13 : Finset (Fin x3)) (x14 : Finset (Fin x4)) (x15 : ℝ), (∀ x16 ∈ x13, ∀ x18 ∈ x14, x10 x16 x18 = x15) ∧ (↑x3 : ℝ) * (↑x4 : ℝ) ≤ (↑x13.card : ℝ) * (↑x14.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x2 : ℝ).rpow (49999 / 100000 : ℝ))) := by
  rcases h₂ with ⟨C, hC, hrect⟩
  refine ⟨C, hC, fun R m n hR hm hn hm2 hn2 M hbool hrank => ?_⟩
  by_cases hmn : m ≤ n
  · exact hrect R m n hR hm hn hm2 hn2 hmn M hbool hrank
  · exact h₁ C R m n M hbool hrank
      (fun N hNbool hNrank => hrect R n m hR hn hm hn2 hm2 (Nat.le_of_not_ge hmn) N hNbool hNrank)

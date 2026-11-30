import Mathlib

-- child 1 zh: 稀疏布尔矩阵存在达到目标面积下界的单色矩形
-- child 1 en: Sparse Boolean matrices have a monochromatic rectangle of the required area
-- child 2 zh: 布尔补矩阵的秩至多增加一
-- child 2 en: Taking the entrywise complement increases rank by at most one

theorem Conjectures.Cuts.Cutbc626dd829b4fab408b6416f
    (h₁ : ∃ C : ℝ, 0 < C ∧ ∀ (R m n : ℕ), 1000 ≤ R → 0 < m → 0 < n →
      m ≤ 2 ^ R → n ≤ 2 ^ R →
      ∀ M : Matrix (Fin m) (Fin n) ℝ,
        (∀ i j, M i j = 0 ∨ M i j = 1) →
        M.rank ≤ R + 1 →
        2 * (∑ i : Fin m, ∑ j : Fin n, M i j) ≤ (m : ℝ) * (n : ℝ) →
        ∃ (A : Finset (Fin m)) (B : Finset (Fin n)) (v : ℝ),
          (∀ i ∈ A, ∀ j ∈ B, M i j = v) ∧
          (m : ℝ) * (n : ℝ) ≤
            (A.card : ℝ) * (B.card : ℝ) * Real.rpow (2 : ℝ) (C * (R : ℝ).rpow (49999 / 100000 : ℝ)))
    (h₂ : ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
      (Matrix.of (fun (i : Fin m) (j : Fin n) => (1 : ℝ) - M i j)).rank ≤ M.rank + 1) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 x4 : ℕ), (1000 : ℕ) ≤ x2 → (0 : ℕ) < x3 → (0 : ℕ) < x4 → x3 ≤ (2 : ℕ) ^ x2 → x4 ≤ (2 : ℕ) ^ x2 → ∀ (x10 : Matrix (Fin x3) (Fin x4) ℝ), (∀ (x11 : Fin x3) (x12 : Fin x4), x10 x11 x12 = (0 : ℝ) ∨ x10 x11 x12 = (1 : ℝ)) → x10.rank ≤ x2 → (↑x2 : ℝ).rpow (49999 / 100000 : ℝ) < (↑x10.rank : ℝ) → ∃ (x14 : Finset (Fin x3)) (x15 : Finset (Fin x4)) (x16 : ℝ), (∀ x17 ∈ x14, ∀ x19 ∈ x15, x10 x17 x19 = x16) ∧ (↑x3 : ℝ) * (↑x4 : ℝ) ≤ (↑x14.card : ℝ) * (↑x15.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x2 : ℝ).rpow (49999 / 100000 : ℝ))) := by
  obtain ⟨C, hC, hsparse⟩ := h₁
  refine ⟨C, hC, ?_⟩
  intro R m n hR hm hn hm2 hn2 M hbool hrank _hhigh
  by_cases hdens : 2 * (∑ i : Fin m, ∑ j : Fin n, M i j) ≤ (m : ℝ) * (n : ℝ)
  · exact hsparse R m n hR hm hn hm2 hn2 M hbool (Nat.le_succ_of_le hrank) hdens
  · let M' : Matrix (Fin m) (Fin n) ℝ := Matrix.of (fun i j => (1 : ℝ) - M i j)
    have hbool' : ∀ i j, M' i j = 0 ∨ M' i j = 1 := by
      intro i j
      rcases hbool i j with h | h <;> simp [M', Matrix.of_apply, h]
    have hrank' : M'.rank ≤ R + 1 := (h₂ m n M).trans (Nat.add_le_add_right hrank 1)
    have hsum' : (∑ i : Fin m, ∑ j : Fin n, M' i j) =
        (m : ℝ) * (n : ℝ) - ∑ i : Fin m, ∑ j : Fin n, M i j := by
      simp only [M', Matrix.of_apply, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hdens' : 2 * (∑ i : Fin m, ∑ j : Fin n, M' i j) ≤ (m : ℝ) * (n : ℝ) := by
      linarith only [hsum', lt_of_not_ge hdens]
    obtain ⟨A, B, v, hmono, harea⟩ := hsparse R m n hR hm hn hm2 hn2 M' hbool' hrank' hdens'
    refine ⟨A, B, 1 - v, ?_, harea⟩
    intro i hi j hj
    have hv := hmono i hi j hj
    simp only [M', Matrix.of_apply] at hv
    linarith only [hv]

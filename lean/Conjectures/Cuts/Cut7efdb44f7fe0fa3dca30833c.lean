import Mathlib

-- child 1 zh: 行数为偶数的布尔矩阵满足目标近单色矩形结论。
-- child 1 en: A Boolean matrix with an even number of rows satisfies the target near-monochromatic rectangle conclusion.
-- child 2 zh: 行数为奇数的布尔矩阵满足同一结论。
-- child 2 en: A Boolean matrix with an odd number of rows satisfies the same conclusion.

theorem Conjectures.Cuts.Cut7efdb44f7fe0fa3dca30833c
    (h₁ : ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
      (0 : ℕ) < m → (0 : ℕ) < n →
      (∀ i j, M i j = (0 : ℝ) ∨ M i j = (1 : ℝ)) →
      (1 : ℕ) ≤ M.rank →
      M.rank ^ (2 : ℕ) < (Set.range M).ncard →
      M.rank ^ (2 : ℕ) < (Set.range M.transpose).ncard →
      Real.rpow (2 : ℝ) ((300 : ℝ) * (M.rank : ℝ).rpow (49999 / 100000 : ℝ)) <
        ((Set.range M).ncard : ℝ) →
      Even m →
      ∃ (A : Finset (Fin m)) (B : Finset (Fin n)) (v : ℝ),
        (v = (0 : ℝ) ∨ v = (1 : ℝ)) ∧
        (4 : ℕ) * (M.rank + (1 : ℕ)) * {ij ∈ A.product B | M ij.1 ij.2 ≠ v}.card ≤
          A.card * B.card ∧
        (m : ℝ) * (n : ℝ) ≤ (A.card : ℝ) * (B.card : ℝ) *
          Real.rpow (2 : ℝ) ((301 : ℝ) * (M.rank : ℝ).rpow (49999 / 100000 : ℝ)))
    (h₂ : ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
      (0 : ℕ) < m → (0 : ℕ) < n →
      (∀ i j, M i j = (0 : ℝ) ∨ M i j = (1 : ℝ)) →
      (1 : ℕ) ≤ M.rank →
      M.rank ^ (2 : ℕ) < (Set.range M).ncard →
      M.rank ^ (2 : ℕ) < (Set.range M.transpose).ncard →
      Real.rpow (2 : ℝ) ((300 : ℝ) * (M.rank : ℝ).rpow (49999 / 100000 : ℝ)) <
        ((Set.range M).ncard : ℝ) →
      Odd m →
      ∃ (A : Finset (Fin m)) (B : Finset (Fin n)) (v : ℝ),
        (v = (0 : ℝ) ∨ v = (1 : ℝ)) ∧
        (4 : ℕ) * (M.rank + (1 : ℕ)) * {ij ∈ A.product B | M ij.1 ij.2 ≠ v}.card ≤
          A.card * B.card ∧
        (m : ℝ) * (n : ℝ) ≤ (A.card : ℝ) * (B.card : ℝ) *
          Real.rpow (2 : ℝ) ((301 : ℝ) * (M.rank : ℝ).rpow (49999 / 100000 : ℝ))) :
    (∀ (x1 x2 : ℕ) (x3 : Matrix (Fin x1) (Fin x2) ℝ), (0 : ℕ) < x1 → (0 : ℕ) < x2 → (∀ (x6 : Fin x1) (x7 : Fin x2), x3 x6 x7 = (0 : ℝ) ∨ x3 x6 x7 = (1 : ℝ)) → (1 : ℕ) ≤ x3.rank → x3.rank ^ (2 : ℕ) < (Set.range x3).ncard → x3.rank ^ (2 : ℕ) < (Set.range x3.transpose).ncard → Real.rpow (2 : ℝ) ((300 : ℝ) * (↑x3.rank : ℝ).rpow (49999 / 100000 : ℝ)) < (↑(Set.range x3).ncard : ℝ) → ∃ (x11 : Finset (Fin x1)) (x12 : Finset (Fin x2)) (x13 : ℝ), (x13 = (0 : ℝ) ∨ x13 = (1 : ℝ)) ∧ (4 : ℕ) * (x3.rank + (1 : ℕ)) * {x14 ∈ x11.product x12 | x3 x14.1 x14.2 ≠ x13}.card ≤ x11.card * x12.card ∧ (↑x1 : ℝ) * (↑x2 : ℝ) ≤ (↑x11.card : ℝ) * (↑x12.card : ℝ) * Real.rpow (2 : ℝ) ((301 : ℝ) * (↑x3.rank : ℝ).rpow (49999 / 100000 : ℝ))) := by
  intro x1 x2 x3 hx1 hx2 hb hr hrows hcols hbig
  rcases Nat.even_or_odd x1 with he | ho
  · exact h₁ x1 x2 x3 hx1 hx2 hb hr hrows hcols hbig he
  · exact h₂ x1 x2 x3 hx1 hx2 hb hr hrows hcols hbig ho

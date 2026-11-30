import Mathlib

-- child 1 en: In the high-rank regime find a row cluster on a selected set of columns. Each row has at most t disagreements with a common row there, twice rank times t fits within the columns, and the cluster times column area achieves four times the required area.
-- child 1 zh: 在高秩区间寻找行簇及列子集。每行在所选列上与同一中心行至多相差 t 项，列数至少为秩乘 t 的两倍，行簇大小乘列数达到目标面积的四倍。
-- child 2 en: In every Boolean real matrix, a row cluster of radius t on selected columns has a rectangle of one color using all its rows and at least a quarter of those columns whenever their count is at least twice rank times t.
-- child 2 zh: 布尔实矩阵在选定列上的行簇半径为 t，且列数至少为秩乘 t 的两倍时，可保留簇中全部行及至少四分之一的所选列，使矩形单色。

theorem Conjectures.Cuts.Cut8f380e8a0b4b0b3a847da2ea
    (h₁ : ∃ c : ℝ, 0 < c ∧ ∀ R m n : ℕ, 1000 ≤ R → 0 < m → 0 < n →
      m ≤ 2^R → n ≤ 2^R → ∀ M : Matrix (Fin m) (Fin n) ℝ,
      (∀ i j, M i j = 0 ∨ M i j = 1) → M.rank ≤ R →
      (R:ℝ).rpow (49999/100000:ℝ) < (M.rank:ℝ) →
      ∃ (center : Fin m) (A : Finset (Fin m)) (C : Finset (Fin n)) (t : ℕ),
        (∀ i ∈ A, (C.filter fun j => M i j ≠ M center j).card ≤ t) ∧
        2*(M.rank*t) ≤ C.card ∧
        4*(m:ℝ)*n ≤ (A.card:ℝ)*C.card*Real.rpow 2 (c*(R:ℝ).rpow (49999/100000:ℝ)))
    (h₂ : ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
      (∀ i j, M i j = 0 ∨ M i j = 1) → ∀ (center : Fin m)
      (A : Finset (Fin m)) (C : Finset (Fin n)) (t : ℕ),
      (∀ i ∈ A, (C.filter fun j => M i j ≠ M center j).card ≤ t) →
      2*(M.rank*t) ≤ C.card →
      ∃ (B : Finset (Fin n)) (v : ℝ), B ⊆ C ∧ (v = 0 ∨ v = 1) ∧
        (∀ i ∈ A, ∀ j ∈ B, M i j = v) ∧ C.card ≤ 4*B.card) : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 x4 : ℕ), (1000 : ℕ) ≤ x2 → (0 : ℕ) < x3 → (0 : ℕ) < x4 → x3 ≤ (2 : ℕ) ^ x2 → x4 ≤ (2 : ℕ) ^ x2 → ∀ (x10 : Matrix (Fin x3) (Fin x4) ℝ), (∀ (x11 : Fin x3) (x12 : Fin x4), x10 x11 x12 = (0 : ℝ) ∨ x10 x11 x12 = (1 : ℝ)) → x10.rank ≤ x2 → (↑x2 : ℝ).rpow (49999 / 100000 : ℝ) < (↑x10.rank : ℝ) → ∃ (x14 : Finset (Fin x3)) (x15 : Finset (Fin x4)) (x16 : ℝ), (∀ x17 ∈ x14, ∀ x19 ∈ x15, x10 x17 x19 = x16) ∧ (↑x3 : ℝ) * (↑x4 : ℝ) ≤ (↑x14.card : ℝ) * (↑x15.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x2 : ℝ).rpow (49999 / 100000 : ℝ))) := by
  obtain ⟨c,hc,hcluster⟩ := h₁
  refine ⟨c,hc,?_⟩
  intro R m n hR hm hn hmr hnr M hbool hr hhigh
  obtain ⟨center,A,C,t,hball,hbudget,harea⟩ := hcluster R m n hR hm hn hmr hnr M hbool hr hhigh
  obtain ⟨B,v,_,_,hmono,hsize⟩ := h₂ m n M hbool center A C t hball hbudget
  refine ⟨A,B,v,hmono,?_⟩
  let E := Real.rpow 2 (c*(R:ℝ).rpow (49999/100000:ℝ))
  have hE : 0 ≤ E := Real.rpow_nonneg (by norm_num) _
  have hcol : (C.card:ℝ) ≤ 4*(B.card:ℝ) := by exact_mod_cast hsize
  have hprod := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcol (Nat.cast_nonneg A.card)) hE
  change 4*(m:ℝ)*n ≤ (A.card:ℝ)*C.card*E at harea
  change (m:ℝ)*n ≤ (A.card:ℝ)*B.card*E
  linarith only [harea,hprod]

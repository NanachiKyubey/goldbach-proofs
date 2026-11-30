import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.NormNum.Basic

-- child 1 zh: 至多 K 种行型时，最大同型类含有至少总行数除以 K 那么多行。转置给出列型版本，不要求矩阵是布尔的。
-- child 1 en: For at most K distinct rows, the largest equality class has size at least the row count divided by K. Transposition gives the column version.
-- child 2 zh: 仅当行型与列型都超过尺度时，找出面积足够的限制及少量列坐标向量，使所有选中行限制在它们的张成空间中。
-- child 2 en: When both pattern counts exceed the scale threshold, retain a large rectangle and exhibit a short family spanning its restricted rows.

theorem Conjectures.Cuts.Cutb7220ce784f793015b56b44f
    (largest : ∀ (m n K : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
      0 < m → (Set.range M.row).ncard ≤ K →
      ∃ (r : Fin m) (F : Finset (Fin m)),
        (∀ i : Fin m, i ∈ F ↔ M.row i = M.row r) ∧
        (∀ j : Fin m, {i : Fin m | M.row i = M.row j}.ncard ≤ F.card) ∧
        m ≤ F.card * K)
    (crowded :
      let scale (R : ℕ) : ℝ := (R : ℝ) ^ (49999 / 100000 : ℝ)
      ∃ c : ℝ, 0 < c ∧ ∀ R m n : ℕ, 1000 ≤ R → 0 < m → 0 < n →
        m ≤ 2 ^ R → n ≤ 2 ^ R → ∀ M : Matrix (Fin m) (Fin n) ℝ,
        (∀ i j, M i j = 0 ∨ M i j = 1) → M.rank ≤ R + 1 →
        2 * Nat.card {z : Fin m × Fin n // M z.1 z.2 = 1} ≤ m * n →
        (2 : ℝ) ^ scale R < ((Set.range M.row).ncard : ℝ) →
        (2 : ℝ) ^ scale R < ((Set.range M.col).ncard : ℝ) →
        ∃ (A : Finset (Fin m)) (B : Finset (Fin n)), A.Nonempty ∧ B.Nonempty ∧
          (m : ℝ) * n ≤ (A.card : ℝ) * B.card * (2 : ℝ) ^ (c * scale R) ∧
          ∃ (d : ℕ) (v : Fin d → (↥B → ℝ)), (d : ℝ) ≤ scale R ∧
            ∀ i : ↥A, (fun j : ↥B => M i.val j.val) ∈ Submodule.span ℝ (Set.range v)) :
    (have x1 : ℕ → ℝ := fun (x1 : ℕ) => ↑x1 ^ (49999 / 100000 : ℝ); ∃ (x2 : ℝ), (0 : ℝ) < x2 ∧ ∀ (x3 x4 x5 : ℕ), (1000 : ℕ) ≤ x3 → (0 : ℕ) < x4 → (0 : ℕ) < x5 → x4 ≤ (2 : ℕ) ^ x3 → x5 ≤ (2 : ℕ) ^ x3 → ∀ (x11 : Matrix (Fin x4) (Fin x5) ℝ), (∀ (x12 : Fin x4) (x13 : Fin x5), x11 x12 x13 = (0 : ℝ) ∨ x11 x12 x13 = (1 : ℝ)) → x11.rank ≤ x3 + (1 : ℕ) → (2 : ℕ) * Nat.card { x14 : Fin x4 × Fin x5 // x11 x14.1 x14.2 = (1 : ℝ) } ≤ x4 * x5 → ∃ (x15 : Finset (Fin x4)) (x16 : Finset (Fin x5)), x15.Nonempty ∧ x16.Nonempty ∧ ↑x4 * ↑x5 ≤ ↑x15.card * ↑x16.card * (2 : ℝ) ^ (x2 * x1 x3) ∧ ↑(x11.submatrix (fun (x17 : ↥x15) => ↑x17) fun (x17 : ↥x16) => ↑x17).rank ≤ x1 x3) := by
  classical
  obtain ⟨c, hc, high⟩ := crowded
  let C : ℝ := max 1 c
  have hC₁ : (1 : ℝ) ≤ C := le_max_left _ _
  have hCc : c ≤ C := le_max_right _ _
  refine ⟨C, hc.trans_le hCc, ?_⟩
  intro R m n hR hm hn hmR hnR M hBool hRank hDensity
  let t : ℝ := (R : ℝ) ^ (49999 / 100000 : ℝ)
  have hR₁ : (1 : ℝ) ≤ (R : ℝ) := by
    exact_mod_cast (show 1 ≤ R from (by decide : 1 ≤ 1000).trans hR)
  have ht : 1 ≤ t := Real.one_le_rpow hR₁ (by norm_num)
  have cost {s : ℝ} (hs : s ≤ C) : (2 : ℝ) ^ (s * t) ≤ (2 : ℝ) ^ (C * t) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hs (zero_le_one.trans ht))
  have hsmall : (2 : ℝ) ^ t ≤ (2 : ℝ) ^ (C * t) := by simpa only [one_mul] using cost hC₁
  have fiberCost {a f K : ℕ} (ha : a ≤ f * K) (hk : (K : ℝ) ≤ (2 : ℝ) ^ t) :
      (a : ℝ) ≤ (f : ℝ) * (2 : ℝ) ^ (C * t) := by
    have hcast : (a : ℝ) ≤ (f : ℝ) * (K : ℝ) := by exact_mod_cast ha
    exact hcast.trans (mul_le_mul_of_nonneg_left (hk.trans hsmall) (Nat.cast_nonneg f))
  have rankOne {ι κ : Type} [Fintype κ] (D : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ)
      (h : ∀ i j, D i j = x i * y j) : (D.rank : ℝ) ≤ t := by
    have eqv : D = Matrix.vecMulVec x y := Matrix.ext h
    have hnat : D.rank ≤ 1 := by rw [eqv]; exact Matrix.rank_vecMulVec_le x y
    exact (show (D.rank : ℝ) ≤ 1 by exact_mod_cast hnat).trans ht
  by_cases hr : ((Set.range M.row).ncard : ℝ) ≤ (2 : ℝ) ^ t
  · obtain ⟨r, A, memA, _, count⟩ := largest m n (Set.range M.row).ncard M hm le_rfl
    let B : Finset (Fin n) := Finset.univ
    refine ⟨A, B, ⟨r, (memA r).2 rfl⟩, ⟨⟨0, hn⟩, Finset.mem_univ _⟩, ?_, ?_⟩
    · simpa only [B, Finset.card_univ, Fintype.card_fin,
        mul_right_comm (A.card : ℝ) ((2 : ℝ) ^ (C * t)) (n : ℝ)] using
        mul_le_mul_of_nonneg_right (fiberCost count hr) (Nat.cast_nonneg n)
    · apply rankOne (M.submatrix (fun i : A => i.val) (fun j : B => j.val))
        (fun _ : A => 1) (fun j : B => M r j.val)
      intro i j
      change M i.val j.val = 1 * M r j.val
      simpa only [Matrix.row_apply, one_mul] using congrFun ((memA i.val).1 i.property) j.val
  by_cases hcol : ((Set.range M.col).ncard : ℝ) ≤ (2 : ℝ) ^ t
  · obtain ⟨s, B, memB, _, count⟩ := largest n m (Set.range M.col).ncard M.transpose hn le_rfl
    let A : Finset (Fin m) := Finset.univ
    refine ⟨A, B, ⟨⟨0, hm⟩, Finset.mem_univ _⟩, ⟨s, (memB s).2 rfl⟩, ?_, ?_⟩
    · simpa only [A, Finset.card_univ, Fintype.card_fin, mul_assoc] using
        mul_le_mul_of_nonneg_left (fiberCost count hcol) (Nat.cast_nonneg m)
    · apply rankOne (M.submatrix (fun i : A => i.val) (fun j : B => j.val))
        (fun i : A => M i.val s) (fun _ : B => 1)
      intro i j
      change M i.val j.val = M i.val s * 1
      simpa only [Matrix.row_apply, Matrix.transpose_apply, mul_one] using
        congrFun ((memB j.val).1 j.property) i.val
  obtain ⟨A, B, hA, hB, area, d, v, hd, rows⟩ :=
    high R m n hR hm hn hmR hnR M hBool hRank hDensity (lt_of_not_ge hr) (lt_of_not_ge hcol)
  refine ⟨A, B, hA, hB, area.trans (mul_le_mul_of_nonneg_left (cost hCc)
    (mul_nonneg (Nat.cast_nonneg A.card) (Nat.cast_nonneg B.card))), ?_⟩
  let D : Matrix A B ℝ := M.submatrix (fun i : A => i.val) (fun j : B => j.val)
  have inclusion : Submodule.span ℝ (Set.range D.row) ≤ Submodule.span ℝ (Set.range v) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact rows i
  have dim : D.rank ≤ d := by
    rw [Matrix.rank_eq_finrank_span_row]
    refine (Submodule.finrank_mono inclusion).trans ?_
    simpa only [Set.finrank, Fintype.card_fin] using finrank_range_le_card (R := ℝ) v
  exact (show (D.rank : ℝ) ≤ (d : ℝ) by exact_mod_cast dim).trans hd

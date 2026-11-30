import Mathlib

theorem Conjectures.Cuts.Task058f2ce5bf55cd27a71361df : (∀ (x1 x2 : ℕ) (x3 : Matrix (Fin x1) (Fin x2) ℝ),   (∀ (x4 : Fin x1) (x5 : Fin x2), x3 x4 x5 = (0 : ℝ) ∨ x3 x4 x5 = (1 : ℝ)) →     have x5 : Matrix (Fin x1) (Fin x2) ℝ := Matrix.of fun (x5 : Fin x1) (x6 : Fin x2) => (1 : ℝ) - x3 x5 x6;     (∀ (x6 : Fin x1) (x7 : Fin x2), x5 x6 x7 = (0 : ℝ) ∨ x5 x6 x7 = (1 : ℝ)) ∧ x3.rank ≤ x5.rank + (1 : ℕ) ∧ x5.rank ≤ x3.rank + (1 : ℕ) ∧ ∑ x6 : Fin x1, ∑ x7 : Fin x2, x3 x6 x7 + ∑ x6 : Fin x1, ∑ x7 : Fin x2, x5 x6 x7 = ↑x1 * ↑x2) := by
  intro m n M h01
  classical
  set M' : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => 1 - M i j with hM'
  have hranksub : ∀ A B : Matrix (Fin m) (Fin n) ℝ, (A - B).rank ≤ A.rank + B.rank := by
    intro A B
    have hmap : (A - B).mulVecLin = A.mulVecLin - B.mulVecLin := by
      ext x
      simp [Matrix.mulVecLin_apply, Matrix.sub_mulVec]
    have hle : (A - B).mulVecLin.range ≤ A.mulVecLin.range ⊔ B.mulVecLin.range := by
      rintro y ⟨x, rfl⟩
      rw [hmap, LinearMap.sub_apply]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left ⟨x, rfl⟩)
        (Submodule.mem_sup_right ⟨x, rfl⟩)
    calc (A - B).rank = Module.finrank ℝ ↥((A - B).mulVecLin.range) := rfl
      _ ≤ Module.finrank ℝ ↥(A.mulVecLin.range ⊔ B.mulVecLin.range) :=
          Submodule.finrank_mono hle
      _ ≤ Module.finrank ℝ ↥A.mulVecLin.range + Module.finrank ℝ ↥B.mulVecLin.range :=
          Submodule.finrank_add_le_finrank_add_finrank _ _
      _ = A.rank + B.rank := rfl
  have hJ : (Matrix.of fun (_ : Fin m) (_ : Fin n) => (1 : ℝ)).rank ≤ 1 := by
    have h1 : (Matrix.of fun (_ : Fin m) (_ : Fin n) => (1 : ℝ)) =
        Matrix.vecMulVec (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) := by
      ext i j
      simp [Matrix.vecMulVec_apply]
    rw [h1]
    exact Matrix.rank_vecMulVec_le _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    simp only [hM', Matrix.of_apply]
    rcases h01 i j with h | h <;> rw [h] <;> norm_num
  · have hdecomp : M = (Matrix.of fun _ _ => (1 : ℝ)) - M' := by
      ext i j
      simp only [hM', Matrix.of_apply, Matrix.sub_apply]
      try ring
    calc M.rank ≤ (Matrix.of fun _ _ => (1 : ℝ)).rank + M'.rank := by
          rw [hdecomp]; exact hranksub _ _
      _ ≤ 1 + M'.rank := Nat.add_le_add_right hJ _
      _ = M'.rank + 1 := Nat.add_comm _ _
  · have hdecomp : M' = (Matrix.of fun _ _ => (1 : ℝ)) - M := by
      ext i j
      simp only [hM', Matrix.of_apply, Matrix.sub_apply]
      try ring
    calc M'.rank ≤ (Matrix.of fun _ _ => (1 : ℝ)).rank + M.rank := by
          rw [hdecomp]; exact hranksub _ _
      _ ≤ 1 + M.rank := Nat.add_le_add_right hJ _
      _ = M.rank + 1 := Nat.add_comm _ _
  · have hpt : ∀ i j, M i j + M' i j = 1 := by
      intro i j
      simp [hM']
    simp_rw [← Finset.sum_add_distrib, hpt]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

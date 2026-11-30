import Mathlib

private theorem complement_rank_le (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ) :
    (Matrix.of fun (i : Fin m) (j : Fin n) => (1 : ℝ) - M i j).rank ≤ M.rank + 1 := by
  let M' : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => (1 : ℝ) - M i j
  let u : Fin n → ℝ := fun _ => (1 : ℝ)
  let W := Submodule.span ℝ (Set.range M.row)
  let V := Submodule.span ℝ ({u} : Set (Fin n → ℝ))
  have hIncl : Submodule.span ℝ (Set.range M'.row) ≤ W ⊔ V := by
    apply Submodule.span_le.mpr
    rintro f ⟨i, rfl⟩
    have hw : M.row i ∈ W := Submodule.subset_span ⟨i, rfl⟩
    have hu : u ∈ V := Submodule.subset_span (by simp)
    have hrow : M'.row i = u - M.row i := funext fun j => rfl
    rw [hrow]
    exact (W ⊔ V).sub_mem (show u ∈ W ⊔ V from (show V ≤ W ⊔ V from le_sup_right) hu)
      (show M.row i ∈ W ⊔ V from (show W ≤ W ⊔ V from le_sup_left) hw)
  have hV : Module.finrank ℝ V ≤ 1 := by
    simpa [V] using (finrank_span_le_card (R := ℝ) ({u} : Set (Fin n → ℝ)))
  have hW : Module.finrank ℝ W = M.rank := M.rank_eq_finrank_span_row.symm
  have hM' : M'.rank = Module.finrank ℝ (Submodule.span ℝ (Set.range M'.row)) :=
    M'.rank_eq_finrank_span_row
  calc
    M'.rank = Module.finrank ℝ (Submodule.span ℝ (Set.range M'.row)) := hM'
    _ ≤ Module.finrank ℝ (W ⊔ V : Submodule ℝ (Fin n → ℝ)) := Submodule.finrank_mono hIncl
    _ ≤ Module.finrank ℝ W + Module.finrank ℝ V :=
      Submodule.finrank_add_le_finrank_add_finrank W V
    _ ≤ M.rank + 1 := by omega

theorem Conjectures.Cuts.Taskc2a4650598fbb9be1349f2f2 : (∀ (x1 x2 : ℕ) (x3 : Matrix (Fin x1) (Fin x2) ℝ), (Matrix.of fun (x4 : Fin x1) (x5 : Fin x2) => (1 : ℝ) - x3 x4 x5).rank ≤ x3.rank + (1 : ℕ) ∧ x3.rank ≤ (Matrix.of fun (x4 : Fin x1) (x5 : Fin x2) => (1 : ℝ) - x3 x4 x5).rank + (1 : ℕ)) := by
  intro m n M
  refine ⟨complement_rank_le m n M, ?_⟩
  let M' : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => (1 : ℝ) - M i j
  have hinv : (Matrix.of fun (i : Fin m) (j : Fin n) => (1 : ℝ) - M' i j) = M := by
    ext i j
    simp [M']
  simpa only [hinv] using complement_rank_le m n M'

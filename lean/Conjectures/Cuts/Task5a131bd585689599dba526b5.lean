import Mathlib

theorem Conjectures.Cuts.Task5a131bd585689599dba526b5 : (∀ (x1 x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ) (x5 : Finset (Fin x2)) (x6 : Finset (Fin x3)) (x7 : ℝ), (∀ (x8 : Fin x2) (x9 : Fin x3), x4 x8 x9 = (0 : ℝ) ∨ x4 x8 x9 = (1 : ℝ)) → x4.rank ≤ x1 + (1 : ℕ) → x7 = (0 : ℝ) ∨ x7 = (1 : ℝ) → (∀ x11 ∈ x5, (2 : ℕ) * (x1 + (2 : ℕ)) * {x13 ∈ x6 | x4 x11 x13 ≠ x7}.card ≤ x6.card) → ∃ x12 ⊆ x6, x6.card ≤ (2 : ℕ) * x12.card ∧ ∀ x13 ∈ x5, ∀ x15 ∈ x12, x4 x13 x15 = x7) := by
  classical
  intro R m n M I J v _ hRank _ hLight
  let C : Matrix (Fin m) (Fin n) ℝ :=
    Matrix.vecMulVec (fun _ => 1) (fun _ => v)
  let E : Matrix (Fin m) (Fin n) ℝ := M - C
  have hC : C.rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
  have hRange : LinearMap.range E.mulVecLin ≤
      LinearMap.range M.mulVecLin ⊔ LinearMap.range C.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    change (M - C).mulVec x ∈ _
    rw [Matrix.sub_mulVec]
    exact Submodule.sub_mem _
      (Submodule.mem_sup_left ⟨x, rfl⟩)
      (Submodule.mem_sup_right ⟨x, rfl⟩)
  have hE : E.rank ≤ R + 2 := by
    have h := (Submodule.finrank_mono hRange).trans
      (Submodule.finrank_add_le_finrank_add_finrank
        (LinearMap.range M.mulVecLin) (LinearMap.range C.mulVecLin))
    change E.rank ≤ M.rank + C.rank at h
    omega

  let S : Set (Fin n → ℝ) := E.row '' (I : Set (Fin m))
  obtain ⟨T, hTsub, hTcard, hTspan, _⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn ℝ S
  have hSsub : S ⊆ Set.range E.row := by
    rintro r ⟨i, _, rfl⟩
    exact ⟨i, rfl⟩
  have hTsize : T.card ≤ R + 2 := by
    calc
      T.card = Module.finrank ℝ (Submodule.span ℝ S) := hTcard
      _ ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range E.row)) :=
        Submodule.finrank_mono (Submodule.span_mono hSsub)
      _ = E.rank := (Matrix.rank_eq_finrank_span_row E).symm
      _ ≤ R + 2 := hE

  let errors (r : Fin n → ℝ) := J.filter (fun j => r j ≠ 0)
  let bad := T.biUnion errors
  have hBadSub : bad ⊆ J := by
    intro j hj
    obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp hj
    exact (Finset.mem_filter.mp hr).1
  have hErr (i : Fin m) (j : Fin n) : E.row i j = M i j - v := by
    simp [E, C, Matrix.row, Matrix.vecMulVec]
  have hEach (r : Fin n → ℝ) (hr : r ∈ T) :
      2 * (R + 2) * (errors r).card ≤ J.card := by
    obtain ⟨i, hi, rfl⟩ := hTsub hr
    simpa only [errors, hErr, sub_ne_zero] using hLight i hi
  have hScaled : 2 * (R + 2) * bad.card ≤ (R + 2) * J.card := calc
    _ ≤ 2 * (R + 2) * ∑ r ∈ T, (errors r).card :=
      Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ = ∑ r ∈ T, 2 * (R + 2) * (errors r).card := Finset.mul_sum _ _ _
    _ ≤ ∑ _r ∈ T, J.card := Finset.sum_le_sum hEach
    _ = T.card * J.card := by simp
    _ ≤ (R + 2) * J.card := Nat.mul_le_mul_right _ hTsize
  have hBad : 2 * bad.card ≤ J.card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < R + 2 by omega)
    simpa only [Nat.mul_assoc, Nat.mul_left_comm] using hScaled
  refine ⟨J \ bad, Finset.sdiff_subset, ?_, ?_⟩
  · have h := Finset.card_sdiff_add_card_eq_card hBadSub
    omega
  · intro i hi j hj
    obtain ⟨hjJ, hjGood⟩ := Finset.mem_sdiff.mp hj
    let evalAt : (Fin n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj j
    have hvanish : Submodule.span ℝ (T : Set (Fin n → ℝ)) ≤ LinearMap.ker evalAt := by
      apply Submodule.span_le.mpr
      intro r hr
      change r j = 0
      by_contra hne
      exact hjGood (Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_filter.mpr ⟨hjJ, hne⟩⟩)
    have hrow : E.row i ∈ Submodule.span ℝ (T : Set (Fin n → ℝ)) := by
      rw [hTspan]
      exact Submodule.subset_span ⟨i, hi, rfl⟩
    have hzero : E.row i j = 0 := hvanish hrow
    exact sub_eq_zero.mp ((hErr i j).symm.trans hzero)

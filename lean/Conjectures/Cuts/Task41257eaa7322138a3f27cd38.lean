import Mathlib

-- adapted from Conjectures.Cuts.Taske94b78f29bbb55ecf8c0597e (span of the difference rows,
-- a finset spanning set of size at most the rank, and its error columns)
theorem Conjectures.Cuts.Task41257eaa7322138a3f27cd38 :
    ∀ (x1 x2 : ℕ) (x3 : Matrix (Fin x1) (Fin x2) ℝ), (∀ (x4 : Fin x1) (x5 : Fin x2), x3 x4 x5 = (0 : ℝ) ∨ x3 x4 x5 = (1 : ℝ)) → ∀ (x5 : Fin x1) (x6 : Finset (Fin x1)) (x7 : Finset (Fin x2)) (x8 : ℕ), (∀ x9 ∈ x6, {x11 ∈ x7 | x3 x9 x11 ≠ x3 x5 x11}.card ≤ x8) → (2 : ℕ) * (x3.rank * x8) ≤ x7.card → ∃ (x11 : Finset (Fin x2)) (x12 : ℝ), x11 ⊆ x7 ∧ (x12 = (0 : ℝ) ∨ x12 = (1 : ℝ)) ∧ (∀ x13 ∈ x6, ∀ x15 ∈ x11, x3 x13 x15 = x12) ∧ x7.card ≤ (4 : ℕ) * x11.card := by
  classical
  intro m n M hBool x5 x6 x7 t hdist hcard
  let row : Fin m → (Fin n → ℝ) := fun i => M i - M x5
  let S : Set (Fin n → ℝ) := row '' (x6 : Set (Fin m))
  have hS_sub : Submodule.span ℝ S ≤ Submodule.span ℝ (Set.range M.row) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, _, rfl⟩
    have h1 : M.row i ∈ Submodule.span ℝ (Set.range M.row) := Submodule.subset_span ⟨i, rfl⟩
    have h2 : M.row x5 ∈ Submodule.span ℝ (Set.range M.row) := Submodule.subset_span ⟨x5, rfl⟩
    exact Submodule.sub_mem _ h1 h2
  obtain ⟨T, hTS, hTc, hTspan, _hTI⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℝ S
  have hT_card : T.card ≤ M.rank := by
    calc T.card = Module.finrank ℝ (Submodule.span ℝ S) := hTc
      _ ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range M.row)) :=
          Submodule.finrank_mono hS_sub
      _ = M.rank := M.rank_eq_finrank_span_row.symm
  let errs : (Fin n → ℝ) → Finset (Fin n) := fun f => x7.filter (fun j => f j ≠ 0)
  have hTerr : ∀ f ∈ T, (errs f).card ≤ t := by
    intro f hf
    obtain ⟨i, hi, rfl⟩ := hTS hf
    have h := hdist i hi
    have heq : errs (row i) = x7.filter (fun j => M i j ≠ M x5 j) := by
      ext j
      simp [errs, row, sub_ne_zero]
    rw [heq]
    exact h
  let U : Finset (Fin n) := T.biUnion errs
  have hU_sub : U ⊆ x7 := by
    intro j hj
    obtain ⟨f, _, hf⟩ := Finset.mem_biUnion.mp hj
    exact (Finset.mem_filter.mp hf).1
  have hU_card : U.card ≤ T.card * t := by
    calc U.card ≤ ∑ f ∈ T, (errs f).card := Finset.card_biUnion_le
      _ ≤ ∑ _f ∈ T, t := Finset.sum_le_sum hTerr
      _ = T.card * t := by simp
  have hU2 : 2 * U.card ≤ x7.card := by
    calc 2 * U.card ≤ 2 * (T.card * t) := Nat.mul_le_mul_left 2 hU_card
      _ ≤ 2 * (M.rank * t) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right t hT_card)
      _ ≤ x7.card := hcard
  let D : Finset (Fin n) := x7 \ U
  have hD_sub : D ⊆ x7 := Finset.sdiff_subset
  have hD : x7.card ≤ 2 * D.card := by
    have hsplit : D.card + U.card = x7.card := Finset.card_sdiff_add_card_eq_card hU_sub
    omega
  have hrow_eq : ∀ i ∈ x6, ∀ j ∈ D, M i j = M x5 j := by
    intro i hi j hj
    have hj7 : j ∈ x7 := (Finset.mem_sdiff.mp hj).1
    have hjU : j ∉ U := (Finset.mem_sdiff.mp hj).2
    let E : (Fin n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj j
    have hKernel : Submodule.span ℝ (T : Set (Fin n → ℝ)) ≤ E.ker := by
      refine Submodule.span_le.mpr ?_
      intro f hf
      refine LinearMap.mem_ker.mpr ?_
      change f j = 0
      by_contra hne
      exact hjU (Finset.mem_biUnion.mpr ⟨f, hf, Finset.mem_filter.mpr ⟨hj7, hne⟩⟩)
    have hmem : row i ∈ Submodule.span ℝ (T : Set (Fin n → ℝ)) := by
      rw [hTspan]
      exact Submodule.subset_span ⟨i, hi, rfl⟩
    have hz : row i j = 0 := LinearMap.mem_ker.mp (hKernel hmem)
    have hz' : M i j - M x5 j = 0 := hz
    exact sub_eq_zero.mp hz'
  let D0 : Finset (Fin n) := D.filter (fun j => M x5 j = 0)
  let D1 : Finset (Fin n) := D.filter (fun j => ¬ M x5 j = 0)
  have hDsplit : D0.card + D1.card = D.card := by
    simpa [D0, D1] using
      Finset.card_filter_add_card_filter_not (s := D) (fun j => M x5 j = 0)
  rcases le_total D0.card D1.card with hle | hle
  · refine ⟨D1, (1 : ℝ), (Finset.filter_subset _ _).trans hD_sub, Or.inr rfl, ?_, ?_⟩
    · intro i hi j hj
      have hjD : j ∈ D := (Finset.mem_filter.mp hj).1
      have hj1 : ¬ M x5 j = 0 := (Finset.mem_filter.mp hj).2
      have heq := hrow_eq i hi j hjD
      rcases hBool x5 j with h0 | h1
      · exact absurd h0 hj1
      · rw [heq]; exact h1
    · omega
  · refine ⟨D0, (0 : ℝ), (Finset.filter_subset _ _).trans hD_sub, Or.inl rfl, ?_, ?_⟩
    · intro i hi j hj
      have hjD : j ∈ D := (Finset.mem_filter.mp hj).1
      have hj0 : M x5 j = 0 := (Finset.mem_filter.mp hj).2
      rw [hrow_eq i hi j hjD]
      exact hj0
    · omega

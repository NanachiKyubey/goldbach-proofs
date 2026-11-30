import Mathlib

theorem Conjectures.Cuts.Task7c5825d2c46cb3605a272e8e :
    (∀ (x1 x2 : ℕ), (0 : ℕ) < x1 → (0 : ℕ) < x2 → ∀ (x5 : Matrix (Fin x1) (Fin x2) ℝ), (∀ (x6 : Fin x1) (x7 : Fin x2), x5 x6 x7 = (0 : ℝ) ∨ x5 x6 x7 = (1 : ℝ)) → ∃ (x7 : Finset (Fin x1)) (x8 : Finset (Fin x2)) (x9 : ℝ), (∀ x10 ∈ x7, ∀ x12 ∈ x8, x5 x10 x12 = x9) ∧ ↑x1 * ↑x2 ≤ ↑x7.card * ↑x8.card * (2 : ℝ) ^ (x5.rank + (1 : ℕ))) := by
  intro m n hm hn M hM01
  classical
  let col : Fin n → (Fin m → ℝ) := fun j i => M i j
  let S : Submodule ℝ (Fin m → ℝ) := Submodule.span ℝ (Set.range col)
  have hS_le : S ≤ LinearMap.range M.mulVecLin := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    refine ⟨Pi.single j (1 : ℝ), ?_⟩
    funext i
    simp [col, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hfinrank_S : Module.finrank ℝ S ≤ M.rank := by
    change Module.finrank ℝ S ≤ Module.finrank ℝ (LinearMap.range M.mulVecLin)
    exact Submodule.finrank_mono hS_le
  obtain ⟨t, ht_sub, ht_span, ht_ind⟩ := exists_linearIndependent ℝ (Set.range col)
  have ht_fin : t.Finite := (Set.finite_range col).subset ht_sub
  let _ : Fintype t := ht_fin.fintype
  have ht_ind_S :
      LinearIndependent ℝ (fun x : t => (⟨x.1, Submodule.subset_span (ht_sub x.2)⟩ : S)) := by
    refine LinearIndependent.of_comp S.subtype ?_
    exact ht_ind
  have hcard_t_le_S : Fintype.card t ≤ Module.finrank ℝ S :=
    ht_ind_S.fintype_card_le_finrank
  have hcard_t : Fintype.card t ≤ M.rank := le_trans hcard_t_le_S hfinrank_S
  let sig : Fin m → (t → Bool) := fun i x => decide (x.1 i = 1)
  have hsig_eq : ∀ i₁ i₂ : Fin m, sig i₁ = sig i₂ → ∀ j : Fin n, M i₁ j = M i₂ j := by
    intro i₁ i₂ hsig j
    have hcol_mem : col j ∈ Submodule.span ℝ t := by
      rw [ht_span]
      exact Submodule.subset_span ⟨j, rfl⟩
    refine Submodule.span_induction (p := fun v _ => v i₁ = v i₂) ?_ ?_ ?_ ?_ hcol_mem
    · intro v hv
      have h01_1 : v i₁ = 0 ∨ v i₁ = 1 := by
        rcases ht_sub hv with ⟨k, rfl⟩
        exact hM01 i₁ k
      have h01_2 : v i₂ = 0 ∨ v i₂ = 1 := by
        rcases ht_sub hv with ⟨k, rfl⟩
        exact hM01 i₂ k
      have hdec : decide (v i₁ = 1) = decide (v i₂ = 1) :=
        congr_fun hsig ⟨v, hv⟩
      have hiff : v i₁ = 1 ↔ v i₂ = 1 := by
        simpa [decide_eq_decide] using hdec
      rcases h01_1 with h1 | h1 <;> rcases h01_2 with h2 | h2
      · rw [h1, h2]
      · exfalso
        have : v i₁ = 1 := hiff.mpr h2
        linarith
      · exfalso
        have : v i₂ = 1 := hiff.mp h1
        linarith
      · rw [h1, h2]
    · simp
    · intro u v _ _ hu hv
      simp [hu, hv]
    · intro a u _ hu
      simp [hu]
  let fiber : (t → Bool) → Finset (Fin m) := fun y => Finset.univ.filter (fun i => sig i = y)
  have hsum_fibers : ∑ y : (t → Bool), (fiber y).card = m := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin m)))
      (t := (Finset.univ : Finset (t → Bool))) (f := sig) (fun _ _ => Finset.mem_univ _)
    simpa [fiber] using h.symm
  obtain ⟨y0, _, hy0_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (t → Bool)) (fun y => (fiber y).card)
      Finset.univ_nonempty
  let A : Finset (Fin m) := fiber y0
  have hm_le_A : m ≤ A.card * 2 ^ M.rank := by
    have h1 : m ≤ ∑ _y : (t → Bool), A.card :=
      le_of_eq_of_le hsum_fibers.symm (Finset.sum_le_sum (fun y _ => hy0_max y (Finset.mem_univ y)))
    have h2 : ∑ _y : (t → Bool), A.card = Fintype.card (t → Bool) * A.card := by
      simp [Finset.sum_const, smul_eq_mul]
    have hcard_bool : Fintype.card (t → Bool) = 2 ^ Fintype.card t := by
      simp
    have hpow_le : 2 ^ Fintype.card t ≤ 2 ^ M.rank :=
      Nat.pow_le_pow_right (by decide) hcard_t
    calc
      m ≤ Fintype.card (t → Bool) * A.card := by rwa [← h2]
      _ = A.card * 2 ^ Fintype.card t := by rw [hcard_bool, mul_comm]
      _ ≤ A.card * 2 ^ M.rank := Nat.mul_le_mul_left A.card hpow_le
  have hA_nonempty : A.Nonempty := by
    by_contra hA_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hA_empty
    rw [hA_empty, Finset.card_empty, zero_mul] at hm_le_A
    omega
  obtain ⟨i0, hi0⟩ := hA_nonempty
  have hA_rows : ∀ i ∈ A, ∀ j : Fin n, M i j = M i0 j := by
    intro i hi j
    have hi_sig : sig i = y0 := (Finset.mem_filter.mp hi).2
    have hi0_sig : sig i0 = y0 := (Finset.mem_filter.mp hi0).2
    exact hsig_eq i i0 (hi_sig.trans hi0_sig.symm) j
  let B0 : Finset (Fin n) := Finset.univ.filter (fun j => M i0 j = 0)
  let B1 : Finset (Fin n) := Finset.univ.filter (fun j => M i0 j = 1)
  have hdisj : Disjoint B0 B1 := by
    rw [Finset.disjoint_left]
    intro j hj0 hj1
    have h0 : M i0 j = 0 := (Finset.mem_filter.mp hj0).2
    have h1 : M i0 j = 1 := (Finset.mem_filter.mp hj1).2
    linarith
  have hunion : B0 ∪ B1 = Finset.univ := by
    ext j
    simp [B0, B1, hM01 i0 j]
  have hcard_sum : B0.card + B1.card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  by_cases hB0 : n ≤ 2 * B0.card
  · refine ⟨A, B0, 0, ?_, ?_⟩
    · intro i hi j hj
      rw [hA_rows i hi j]
      exact (Finset.mem_filter.mp hj).2
    · have hnat : m * n ≤ A.card * B0.card * 2 ^ (M.rank + 1) := by
        have hmul := Nat.mul_le_mul hm_le_A hB0
        calc
          m * n ≤ (A.card * 2 ^ M.rank) * (2 * B0.card) := hmul
          _ = A.card * B0.card * 2 ^ (M.rank + 1) := by ring
      exact_mod_cast hnat
  · have hB1 : n ≤ 2 * B1.card := by omega
    refine ⟨A, B1, 1, ?_, ?_⟩
    · intro i hi j hj
      rw [hA_rows i hi j]
      exact (Finset.mem_filter.mp hj).2
    · have hnat : m * n ≤ A.card * B1.card * 2 ^ (M.rank + 1) := by
        have hmul := Nat.mul_le_mul hm_le_A hB1
        calc
          m * n ≤ (A.card * 2 ^ M.rank) * (2 * B1.card) := hmul
          _ = A.card * B1.card * 2 ^ (M.rank + 1) := by ring
      exact_mod_cast hnat

import Mathlib

theorem Conjectures.Cuts.Task75529b7975e1b7f69dd6bf06 : (∀ (x1 : ℝ), (101 : ℝ) ≤ x1 → ∀ (x3 x4 : ℕ) (x5 : Matrix (Fin x3) (Fin x4) ℝ), (∀ (x6 : Fin x3) (x7 : Fin x4), x5 x6 x7 = (0 : ℝ) ∨ x5 x6 x7 = (1 : ℝ)) → x5.rank ≤ (100 : ℕ) → ∃ (x8 : ℕ), (0 : ℕ) < x8 ∧ ∃ (x9 : Fin x8 → Finset (Fin x3)) (x10 : Fin x8 → Finset (Fin x4)) (x11 : Fin x8 → ℝ), (∀ (x12 : Fin x8), x11 x12 = (0 : ℝ) ∨ x11 x12 = (1 : ℝ)) ∧ (∀ (x12 : Fin x8), ∀ x13 ∈ x9 x12, ∀ x15 ∈ x10 x12, x5 x13 x15 = x11 x12) ∧ (∀ (x12 : Fin x3) (x13 : Fin x4), ∃ (x14 : Fin x8), x12 ∈ x9 x14 ∧ x13 ∈ x10 x14) ∧ (↑x8 : ℝ) ≤ Real.rpow (2 : ℝ) (x1 * (↑x5.rank : ℝ).rpow (49999 / 100000 : ℝ))) := by
  intro C hC m n M hbool hrank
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
        exact hbool i₁ k
      have h01_2 : v i₂ = 0 ∨ v i₂ = 1 := by
        rcases ht_sub hv with ⟨k, rfl⟩
        exact hbool i₂ k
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
  by_cases hr0 : M.rank = 0
  · have hM_zero : ∀ i : Fin m, ∀ j : Fin n, M i j = 0 := by
      intro i j
      have hcol_mem : col j ∈ Submodule.span ℝ t := by
        rw [ht_span]
        exact Submodule.subset_span ⟨j, rfl⟩
      refine Submodule.span_induction (p := fun v _ => v i = 0) ?_ ?_ ?_ ?_ hcol_mem
      · intro v hv
        have hpos : 0 < Fintype.card t := Fintype.card_pos_iff.mpr ⟨⟨v, hv⟩⟩
        omega
      · simp
      · intro u v _ _ hu hv
        simp [hu, hv]
      · intro a u _ hu
        simp [hu]
    refine ⟨1, by decide, fun _ => Finset.univ, fun _ => Finset.univ, fun _ => (0 : ℝ),
      ?_, ?_, ?_, ?_⟩
    · intro _
      left
      rfl
    · intro _ i _ j _
      exact hM_zero i j
    · intro i j
      exact ⟨0, Finset.mem_univ i, Finset.mem_univ j⟩
    · rw [Nat.cast_one]
      exact Real.one_le_rpow (by norm_num)
        (mul_nonneg (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  · have hr1 : 1 ≤ M.rank := by omega
    let k : ℕ := Fintype.card ((t → Bool) × Bool)
    have hk_eq : k = 2 ^ (Fintype.card t + 1) := by
      simp [k, Fintype.card_prod, pow_succ]
    have hk_pos : 0 < k := by
      rw [hk_eq]
      positivity
    have hk_le : k ≤ 2 ^ (M.rank + 1) := by
      rw [hk_eq]
      exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hcard_t 1)
    let e : (t → Bool) × Bool ≃ Fin k := Fintype.equivFin ((t → Bool) × Bool)
    let v_pair : (t → Bool) × Bool → ℝ := fun p => if p.2 then 1 else 0
    let A_pair : (t → Bool) × Bool → Finset (Fin m) := fun p => fiber p.1
    let B_pair : (t → Bool) × Bool → Finset (Fin n) := fun p =>
      Finset.univ.filter (fun j => ∀ i ∈ fiber p.1, M i j = v_pair p)
    refine ⟨k, hk_pos, fun idx => A_pair (e.symm idx), fun idx => B_pair (e.symm idx),
      fun idx => v_pair (e.symm idx), ?_, ?_, ?_, ?_⟩
    · intro idx
      cases h : (e.symm idx).2 <;> simp [v_pair, h]
    · intro idx i hi j hj
      exact (Finset.mem_filter.mp hj).2 i hi
    · intro i j
      let p : (t → Bool) × Bool := (sig i, decide (M i j = 1))
      refine ⟨e p, ?_, ?_⟩
      · simp [A_pair, p, fiber]
      · dsimp only
        rw [Equiv.symm_apply_apply]
        simp only [B_pair, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i' hi'
        have hi'_sig : sig i' = sig i := (Finset.mem_filter.mp hi').2
        rw [hsig_eq i' i hi'_sig j]
        rcases hbool i j with h0 | h1
        · simp [v_pair, p, h0]
        · simp [v_pair, p, h1]
    · have hkR : (k : ℝ) ≤ (2 : ℝ) ^ (M.rank + 1) := by exact_mod_cast hk_le
      have h1r : (1 : ℝ) ≤ (M.rank : ℝ) := by exact_mod_cast hr1
      have hrpow1 : (1 : ℝ) ≤ (M.rank : ℝ).rpow (49999 / 100000 : ℝ) :=
        Real.one_le_rpow h1r (by norm_num)
      have hrle : ((M.rank + 1 : ℕ) : ℝ) ≤ (101 : ℝ) := by
        exact_mod_cast (show M.rank + 1 ≤ 101 by omega)
      have hexp : ((M.rank + 1 : ℕ) : ℝ) ≤
          C * (M.rank : ℝ).rpow (49999 / 100000 : ℝ) := by
        calc
          ((M.rank + 1 : ℕ) : ℝ) ≤ 101 := hrle
          _ ≤ C := hC
          _ = C * 1 := (mul_one C).symm
          _ ≤ C * (M.rank : ℝ).rpow (49999 / 100000 : ℝ) :=
            mul_le_mul_of_nonneg_left hrpow1 (by linarith)
      have hpow : (2 : ℝ) ^ (M.rank + 1) ≤
          Real.rpow (2 : ℝ) (C * (M.rank : ℝ).rpow (49999 / 100000 : ℝ)) := by
        rw [← Real.rpow_natCast (2 : ℝ) (M.rank + 1)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      exact le_trans hkR hpow

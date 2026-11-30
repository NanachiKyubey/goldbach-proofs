import Mathlib

theorem Conjectures.Cuts.Taskdfb6d9834e2c0d02d4b3e1e1 :
    (∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     ∀ (x3 : Finset ℕ),       have x4 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x4 : Fin (4 : ℕ)) => x3;       have x5 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x5 : Fin (4 : ℕ) → ℕ) => ∑ x6 : Fin (4 : ℕ), Polynomial.eval (↑(x5 x6)) x1;       {x6 ∈ x4.product x4 | x5 x6.1 = x5 x6.2 ∧ ∃ (x7 : Equiv.Perm (Fin (4 : ℕ))) (x8 : Equiv.Perm (Fin (4 : ℕ))), x6.1 (x7 (0 : Fin (4 : ℕ))) + x6.2 (x8 (1 : Fin (4 : ℕ))) = x6.2 (x8 (0 : Fin (4 : ℕ))) + x6.1 (x7 (1 : Fin (4 : ℕ))) ∧ x6.1 (x7 (2 : Fin (4 : ℕ))) + x6.2 (x8 (3 : Fin (4 : ℕ))) = x6.2 (x8 (2 : Fin (4 : ℕ))) + x6.1 (x7 (3 : Fin (4 : ℕ)))}.card ≤ (1728 : ℕ) * x3.card ^ (5 : ℕ)) := by
  intro P hdeg A
  dsimp only
  let T : Finset (Fin 4 → ℕ) := Fintype.piFinset fun _ : Fin 4 => A
  let w : (Fin 4 → ℕ) → ℤ := fun u => ∑ i : Fin 4, P.eval (u i : ℤ)
  have hroot_bound (Δ K : ℤ) :
      (A.filter fun x : ℕ => P.eval ((x : ℤ) + Δ) + P.eval (x : ℤ) = K).card ≤ 3 := by
    let L : Polynomial ℤ := Polynomial.X + Polynomial.C Δ
    let Q : Polynomial ℤ := P.comp L + P - Polynomial.C K
    have hL_deg : L.natDegree = 1 := Polynomial.natDegree_X_add_C Δ
    have hL_monic : L.Monic := Polynomial.monic_X_add_C Δ
    have hL_lc : L.leadingCoeff = 1 := hL_monic.leadingCoeff
    have hP_ne : P ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hdeg
      omega
    have hP_lc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
    have hcomp_deg : (P.comp L).natDegree = 3 := by
      rw [Polynomial.natDegree_comp, hdeg, hL_deg]
    have hcomp_lc : (P.comp L).leadingCoeff = P.leadingCoeff := by
      have hL_ne : L.natDegree ≠ 0 := by omega
      rw [Polynomial.leadingCoeff_comp hL_ne, hL_lc, one_pow, mul_one]
    have hQ_coeff3 : Q.coeff 3 = 2 * P.leadingCoeff := by
      simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C]
      have hc1 : (P.comp L).coeff 3 = P.leadingCoeff := by
        rw [← hcomp_deg, Polynomial.coeff_natDegree, hcomp_lc]
      have hc2 : P.coeff 3 = P.leadingCoeff := by
        rw [← hdeg, Polynomial.coeff_natDegree]
      simp only [hc1, hc2, show (3 : ℕ) ≠ 0 by omega, ↓reduceIte, sub_zero]
      ring
    have hQ_ne : Q ≠ 0 := by
      intro h0
      have hc := congrArg (fun f : Polynomial ℤ => f.coeff 3) h0
      rw [hQ_coeff3, Polynomial.coeff_zero] at hc
      omega
    have hQ_deg : Q.natDegree ≤ 3 := by
      have h1 : (P.comp L + P).natDegree ≤ 3 :=
        (Polynomial.natDegree_add_le _ _).trans (by rw [hcomp_deg, hdeg]; omega)
      exact (Polynomial.natDegree_sub_le _ _).trans
        (by rw [Polynomial.natDegree_C]; omega)
    let R : Finset ℕ := A.filter fun x : ℕ => P.eval ((x : ℤ) + Δ) + P.eval (x : ℤ) = K
    have hsub_roots : (R.image (fun x : ℕ => (x : ℤ))) ⊆ Q.roots.toFinset := by
      intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      rw [Finset.mem_filter] at hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def]
      simp only [Q, L, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_comp,
        Polynomial.eval_X, Polynomial.eval_C, hx.2, sub_self]
    calc R.card
        = (R.image (fun x : ℕ => (x : ℤ))).card :=
          (Finset.card_image_of_injective _ Nat.cast_injective).symm
      _ ≤ Q.roots.toFinset.card := Finset.card_le_card hsub_roots
      _ ≤ Q.roots.card := Multiset.toFinset_card_le Q.roots
      _ ≤ Q.natDegree := Polynomial.card_roots' Q
      _ ≤ 3 := hQ_deg
  let S_perm (σ τ : Equiv.Perm (Fin 4)) : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)) :=
    {z ∈ T.product T |
      w z.1 = w z.2 ∧
      z.1 (σ 0) + z.2 (τ 1) = z.2 (τ 0) + z.1 (σ 1) ∧
      z.1 (σ 2) + z.2 (τ 3) = z.2 (τ 2) + z.1 (σ 3)}
  have hT_card : T.card = A.card ^ 4 := by
    simp [T, Fintype.card_piFinset]
  have hperm_bound (σ τ : Equiv.Perm (Fin 4)) : (S_perm σ τ).card ≤ 3 * A.card ^ 5 := by
    let f : ((Fin 4 → ℕ) × (Fin 4 → ℕ)) → (Fin 4 → ℕ) × ℕ := fun z => (z.1, z.2 (τ 0))
    have hf_maps : ∀ z ∈ S_perm σ τ, f z ∈ T ×ˢ A := by
      intro z hz
      rw [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at hz
      refine Finset.mem_product.mpr ⟨hz.1.1, ?_⟩
      exact (Fintype.mem_piFinset.mp hz.1.2) (τ 0)
    have hfib_sum :
        (S_perm σ τ).card = ∑ p ∈ T ×ˢ A, {z ∈ S_perm σ τ | f z = p}.card :=
      Finset.card_eq_sum_card_fiberwise hf_maps
    have hfib_le (p : (Fin 4 → ℕ) × ℕ) : {z ∈ S_perm σ τ | f z = p}.card ≤ 3 := by
      rcases p with ⟨u, a⟩
      let Δ : ℤ := (u (σ 2) : ℤ) - (u (σ 3) : ℤ)
      let v1 : ℤ := (a : ℤ) - ((u (σ 0) : ℤ) - (u (σ 1) : ℤ))
      let K : ℤ := w u - P.eval (a : ℤ) - P.eval v1
      have hcard_inj :
          {z ∈ S_perm σ τ | f z = (u, a)}.card ≤
            (A.filter fun x : ℕ => P.eval ((x : ℤ) + Δ) + P.eval (x : ℤ) = K).card := by
        refine Finset.card_le_card_of_injOn (fun z => z.2 (τ 3)) ?_ ?_
        · intro z hz
          rw [Finset.mem_coe, Finset.mem_filter] at hz
          obtain ⟨hzS, hfz⟩ := hz
          rw [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at hzS
          obtain ⟨⟨_, hvT⟩, hw_eq, hd1, hd2⟩ := hzS
          have hzu : z.1 = u := congrArg Prod.fst hfz
          have hza : z.2 (τ 0) = a := congrArg Prod.snd hfz
          rw [hzu] at hw_eq hd1 hd2
          have hv0 : (z.2 (τ 0) : ℤ) = (a : ℤ) := by rw [hza]
          have hv1 : (z.2 (τ 1) : ℤ) = v1 := by
            dsimp only [v1]
            omega
          have hv2 : (z.2 (τ 2) : ℤ) = (z.2 (τ 3) : ℤ) + Δ := by
            dsimp only [Δ]
            omega
          have hsum_v :
              w z.2 =
                P.eval (z.2 (τ 0) : ℤ) + P.eval (z.2 (τ 1) : ℤ) +
                P.eval (z.2 (τ 2) : ℤ) + P.eval (z.2 (τ 3) : ℤ) := by
            dsimp only [w]
            rw [← Equiv.sum_comp τ (fun i : Fin 4 => P.eval (z.2 i : ℤ))]
            rw [Fin.sum_univ_four]
          rw [Finset.mem_coe, Finset.mem_filter]
          refine ⟨(Fintype.mem_piFinset.mp hvT) (τ 3), ?_⟩
          rw [hv0, hv1, hv2] at hsum_v
          dsimp only [K]
          linarith
        · intro z1 hz1 z2 hz2 h3eq
          dsimp only at h3eq
          rw [Finset.mem_coe, Finset.mem_filter] at hz1 hz2
          obtain ⟨hz1S, hfz1⟩ := hz1
          obtain ⟨hz2S, hfz2⟩ := hz2
          rw [Finset.mem_filter] at hz1S hz2S
          have hu1 : z1.1 = u := congrArg Prod.fst hfz1
          have hu2 : z2.1 = u := congrArg Prod.fst hfz2
          have ha1 : z1.2 (τ 0) = a := congrArg Prod.snd hfz1
          have ha2 : z2.2 (τ 0) = a := congrArg Prod.snd hfz2
          have hd1_1 := hz1S.2.2.1
          have hd2_1 := hz1S.2.2.2
          have hd1_2 := hz2S.2.2.1
          have hd2_2 := hz2S.2.2.2
          rw [hu1] at hd1_1 hd2_1
          rw [hu2] at hd1_2 hd2_2
          refine Prod.ext (hu1.trans hu2.symm) ?_
          funext i
          rw [← τ.apply_symm_apply i]
          generalize τ.symm i = k
          fin_cases k
          · exact ha1.trans ha2.symm
          · change z1.2 (τ 1) = z2.2 (τ 1)
            omega
          · change z1.2 (τ 2) = z2.2 (τ 2)
            omega
          · exact h3eq
      exact hcard_inj.trans (hroot_bound Δ K)
    calc (S_perm σ τ).card
        = ∑ p ∈ T ×ˢ A, {z ∈ S_perm σ τ | f z = p}.card := hfib_sum
      _ ≤ ∑ _p ∈ T ×ˢ A, 3 := Finset.sum_le_sum fun p _ => hfib_le p
      _ = (T ×ˢ A).card * 3 := by simp
      _ = 3 * A.card ^ 5 := by
        rw [Finset.card_product, hT_card]
        ring
  have hsub_union :
      {z ∈ T.product T |
        w z.1 = w z.2 ∧
        ∃ σ τ : Equiv.Perm (Fin 4),
          z.1 (σ 0) + z.2 (τ 1) = z.2 (τ 0) + z.1 (σ 1) ∧
          z.1 (σ 2) + z.2 (τ 3) = z.2 (τ 2) + z.1 (σ 3)} ⊆
      (Finset.univ : Finset (Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4))).biUnion
        (fun p => S_perm p.1 p.2) := by
    intro z hz
    rw [Finset.mem_filter] at hz
    obtain ⟨hzT, hw_eq, σ, τ, hd1, hd2⟩ := hz
    refine Finset.mem_biUnion.mpr ⟨(σ, τ), Finset.mem_univ _, ?_⟩
    exact Finset.mem_filter.mpr ⟨hzT, hw_eq, hd1, hd2⟩
  have hperm_card : Fintype.card (Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4)) = 576 := by
    rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
    norm_num
  calc {z ∈ T.product T |
        w z.1 = w z.2 ∧
        ∃ σ τ : Equiv.Perm (Fin 4),
          z.1 (σ 0) + z.2 (τ 1) = z.2 (τ 0) + z.1 (σ 1) ∧
          z.1 (σ 2) + z.2 (τ 3) = z.2 (τ 2) + z.1 (σ 3)}.card
      ≤ ((Finset.univ : Finset (Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4))).biUnion
          (fun p => S_perm p.1 p.2)).card := Finset.card_le_card hsub_union
    _ ≤ ∑ p ∈ (Finset.univ : Finset (Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4))),
          (S_perm p.1 p.2).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ (Finset.univ : Finset (Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4))),
          (3 * A.card ^ 5) := Finset.sum_le_sum fun p _ => hperm_bound p.1 p.2
    _ = Fintype.card (Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4)) * (3 * A.card ^ 5) := by
        simp
    _ = 1728 * A.card ^ 5 := by
        rw [hperm_card]
        ring

import GRHCompact.Lib.Weil.Fock.EntireTheta

/-! Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
result; see Lib.Weil.DualPair.PairSplitting).

This file: Finite part of the Weil representation: stable, smooth, vacuum characterised by lattice
invariance. -/

open IsLocallyConstant Matrix Submodule

variable {E} [Field E] [CMType E] [WeilData E] {n}
  [Fintype n] {s} {V : Space E n s} {f} (x)

namespace Space

/-- The finite part 𝒲_f: the subspace of 𝒮(V) spanned by the translates of the vacuum under the
finite Heisenberg operators `Space.finHeisOp`. -/
noncomputable def finitePart (V : Space E n s) := span ℂ (.range (V.finHeisOp · V.vacElem))

@[simp] lemma vacElem_mem_finitePart : V.vacElem ∈ V.finitePart := subset_span ⟨0, by simp⟩

lemma finHeisOp_mem_finitePart : f ∈ V.finitePart → V.finHeisOp x f ∈ V.finitePart := by
  apply span_induction <;> aesop (add simp [finHeisOp_finHeisOp, finitePart])

attribute [local simp] add_mem stdLattice.semichar projOn_finHeisOp integrated_finHeisOp
  finHeisOp_mem_finitePart smul_mem

lemma rho_finVec_mem_finitePart : f ∈ V.finitePart → V.ϱ (finVec x) f ∈ V.finitePart :=
  (smul_mem_iff _ (semichar_ne_zero _)).1 ∘ finHeisOp_mem_finitePart x

@[simp] lemma projReal_of_mem_finitePart : f ∈ V.finitePart → V.projReal f =
  f := by apply span_induction <;> aesop

/-- For f in the finite part 𝒲_f, the map x ↦ ϱ(αx)f on finite adelic vectors x is locally
constant. -/
lemma isLocallyConstant_rho_finVec : f ∈ V.finitePart → IsLocallyConstant fun x ↦
  V.ϱ (finVec x) f := by
  apply span_induction <;> simp_all [of_constant, comp₂]
  refine fun z ↦ (iff_exists_open _).2 fun x ↦
    ⟨_, (stdLattice.isOpen_stdLattice.preimage_of_continuous (f := (x - ·))).and
    ((isLocallyConstant_psi₀ {_}).preimage ?_), ⟨by simp, rfl⟩, fun d h ↦ by
    nth_rw 1 [← finHeisOp_vacElem h.1]
    simp [finHeisOp, ↓rho_finVec, smul_smul, ← AddChar.map_add_eq_mul]
    rw [h.2]; ring⟩
  fun_prop

lemma projOn_mem_finitePart {S} : f ∈ V.finitePart →
  V.projOn S f ∈ V.finitePart := by apply span_induction <;> aesop

/-- The finite adelic unitary group preserves the finite part: if f lies in 𝒲_f, then so does
ω(1,g)f for every finite point g. -/
lemma omega_mem_finitePart g : f ∈ V.finitePart → V.ω (1, g) f ∈ V.finitePart := by
  apply span_induction <;> simp_all (maxDischargeDepth := 5) [omega_vacElem_sum, finsum_induction]

/-- Let g be in G_f and f in the finite part 𝒲_f. If all operators `Space.finHeisOp` at gy, y in
Ô^n, fix f, then f is a complex multiple of ω(g)vac. -/
lemma exists_eq_smul_omega_vacElem {g : Gf E n} (hf : f ∈ V.finitePart)
    (h_fix : ∀ y ∈ stdLattice E n, V.finHeisOp (g.1.1 *ᵥ y) f = f) :
    ∃ c : ℂ, f = c • V.ω (1, g) V.vacElem := by
  -- `f' = ω(g⁻¹) f` is fixed by the lattice and by `V.projReal`, so it is a multiple of the vacuum:
  -- `⟨vacElem, f'⟩ vacElem = projReal (projOn univ f')` by `dataInner_vacElem_smul_vacElem`.
  let f' : 𝒮 V := V.ω (1, g⁻¹) f
  have huniv : (Set.univ : Set (FinPlace E)).conjClosure = Set.univ := by simp [Set.conjClosure]
  have h_fin : V.projOn Set.univ f' = f' := by
    have h_fix' (y : n → 𝔸f E) (hy : y ∈ stdLattice E n) : V.finHeisOp y f' = f' := by
      have h_eq := congrArg (V.ω ((1, g⁻¹) : _ × Gf E n)) (h_fix y hy)
      rw [omega_finHeisOp] at h_eq
      have hmat : g⁻¹.1.1 * g.1.1 = (1 : Matrix n n (𝔸f E)) :=
        (Units.val_mul g.1⁻¹ g.1).symm.trans (congrArg Units.val (inv_mul_cancel g.1))
      have hvec : g⁻¹.1.1 *ᵥ (g.1.1 *ᵥ y) = y :=
        (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ y) hmat).trans (one_mulVec y))
      change V.finHeisOp (g⁻¹.1.1 *ᵥ (g.1.1 *ᵥ y)) f' = f' at h_eq
      exact (congrArg (fun x ↦ V.finHeisOp x f') hvec.symm).trans h_eq
    simpa only [ContinuousLinearMap.id_apply] using
      V.map_projOn_eq_const (S := Set.univ) (ContinuousLinearMap.id ℂ (𝒮 V))
        (f := f') (c := f') (fun y hy ↦ by
          simpa only [ContinuousLinearMap.id_apply, huniv, idem_univ, one_smul] using h_fix' y hy)
  have h_real : V.projReal f' = f' := projReal_of_mem_finitePart (omega_mem_finitePart g⁻¹ hf)
  have h_vac : V.dataInner V.vacElem f' • V.vacElem = f' := by
    rw [dataInner_vacElem_smul_vacElem, h_fin, h_real]
  refine ⟨V.dataInner V.vacElem f', ?_⟩
  calc f = V.ω (1, g) f' := by simp [f', rep_apply_apply, Prod.mk_one_one]
    _ = V.ω (1, g) (V.dataInner V.vacElem f' • V.vacElem) := by rw [h_vac]
    _ = V.dataInner V.vacElem f' • V.ω (1, g) V.vacElem := by rw [map_smul]

/-- Vectors of the finite part are smooth: for f in 𝒲_f, ω(1,k)f = f for all k in a
neighbourhood of 1 in the finite adelic unitary group. -/
lemma eventually_omega_eq_self : f ∈ V.finitePart → ∀ᶠ k in nhds 1, V.ω (1, k) f = f := by
  apply span_induction <;> simp <;> intros <;> try apply Filter.EventuallyEq.comp₂ <;> tauto
  filter_upwards [((isLocallyConstant_rho_finVec V.vacElem_mem_finitePart).comp_continuous (f :=
    (·.1.1 *ᵥ ‹_›)) (by fun_prop)).eventually_eq 1, isOpen_Kf.mem_nhds (by simp)]
  simp_all [finHeisOp, @ω_of_mem_Kf (S := ⊤)]

attribute [irreducible] finitePart

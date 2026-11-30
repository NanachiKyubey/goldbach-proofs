import GBLinnikMinorConjugateGeneral

noncomputable section
namespace GBLinnikMinorConjugateGeneral
open GBLinnikMinorConjugate

abbrev ConductorFiber (N q : ℕ) :=
  {χ : DirichletCharacter ℂ N // χ.conductor=q ∧ χ≠1}

private def liftFiber {N q : ℕ} [NeZero N] (hqN : q ∣ N)
    (χ : PrimitiveNonprincipal q) : ConductorFiber N q :=
  ⟨DirichletCharacter.changeLevel hqN χ.val,
    (DirichletCharacter.conductor_changeLevel χ.val hqN).trans
      ((DirichletCharacter.isPrimitive_def χ.val).mp χ.property.2),
    fun h => χ.property.1 ((DirichletCharacter.changeLevel_eq_one_iff hqN).mp h)⟩

private def dropFiber {N q : ℕ} [NeZero N]
    (χ : ConductorFiber N q) : PrimitiveNonprincipal q := by
  obtain ⟨χ, hq, hχ⟩ := χ
  subst q
  refine ⟨χ.primitiveCharacter, ?_, χ.primitiveCharacter_isPrimitive⟩
  intro h
  apply hχ
  simpa only [h,map_one] using χ.changeLevel_primitiveCharacter.symm

private theorem lift_drop {N q : ℕ} [NeZero N] (hqN : q ∣ N)
    (χ : ConductorFiber N q) : liftFiber hqN (dropFiber χ) = χ := by
  obtain ⟨χ, hq, hχ⟩ := χ
  subst q
  apply Subtype.ext
  exact χ.changeLevel_primitiveCharacter

/-- Exact reindexing from primitive characters at q to the nonprincipal
conductor-q fiber of all characters at N. -/
def conductorFiberEquiv {N q : ℕ} [NeZero N] (hqN : q ∣ N) :
    PrimitiveNonprincipal q ≃ ConductorFiber N q where
  toFun := liftFiber hqN
  invFun := dropFiber
  left_inv χ := by
    have h := congrArg Subtype.val (lift_drop hqN (liftFiber hqN χ))
    exact Subtype.ext (DirichletCharacter.changeLevel_injective hqN h)
  right_inv := lift_drop hqN

theorem conductorFiberEquiv_val {N q : ℕ} [NeZero N] (hqN : q ∣ N)
    (χ : PrimitiveNonprincipal q) :
    (conductorFiberEquiv hqN χ).val = DirichletCharacter.changeLevel hqN χ.val := rfl

theorem conductorFiberEquiv_symm_primitive {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ≠1) :
    ((conductorFiberEquiv χ.conductor_dvd_level).symm ⟨χ,rfl,hχ⟩).val =
      χ.primitiveCharacter := rfl

open scoped BigOperators
open GBLinnikMajorAnalyticHadamardInputs GBLinnikMajorAnalyticCompletedZeros
open GBLinnikWeilEndpoint (joint)

theorem original_modulus_fiber_bound {N q : ℕ} [NeZero N] [NeZero q] (hqN : q∣N)
    (ψ : AddChar (ZMod N) ℂ) (hGRH : rightNonvanishing)
    {lam : ℝ} (hl : 0<lam) (u : ℝ) (F : ℝ → ℝ)
    (hF : ∀ t, joint |t| |u|≤F t)
    (hs : ∀ χ : PrimitiveNonprincipal q, Summable fun z : zeros χ.val =>
      (analyticOrderNatAt χ.val.LFunction z.val : ℝ)*F z.val.im) :
    letI := Fintype.ofFinite (ConductorFiber N q)
    (∑ χ : ConductorFiber N q, ‖gaussSum χ.val ψ‖ *
       (√(2*lam/Real.pi)*‖actualResidue (dropFiber χ).val lam u‖)) ≤
      ∑ χ : ConductorFiber N q, ‖gaussSum χ.val ψ‖ * actualEnvelope (dropFiber χ).val F := by
  letI := Fintype.ofFinite (ConductorFiber N q)
  letI := Fintype.ofFinite (PrimitiveNonprincipal q)
  let e := conductorFiberEquiv hqN
  rw [← e.sum_comp, ← e.sum_comp]
  have hd (χ : PrimitiveNonprincipal q) : dropFiber (e χ) = χ := e.left_inv χ
  have hv (χ : PrimitiveNonprincipal q) : (e χ).val = DirichletCharacter.changeLevel hqN χ.val := rfl
  simp only [hd,hv]
  exact induced_gauss_bound hqN ψ hGRH hl u F hF hs

#print axioms conductorFiberEquiv
#print axioms original_modulus_fiber_bound
end GBLinnikMinorConjugateGeneral

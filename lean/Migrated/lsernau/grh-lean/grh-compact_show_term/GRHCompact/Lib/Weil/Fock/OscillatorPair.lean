import GRHCompact.Lib.Weil.Fock.FockHarmonicCoeff
import GRHCompact.Lib.Weil.DualPair.Kronecker
import GRHCompact.Lib.DiscreteSeries.Rigidity.AnalyticVectors

/-! Known result: the Bargmann–Fock model of the harmonic (oscillator) representation of U(p,q). The
space here is the L¹ (Feichtinger) space of vacuum coefficients instead of the Hilbert Fock space.
No kernel formula is proved, only the derivative and coefficients between harmonic polynomials, with
weighted moments in place of Schwartz seminorms. Source: M. G. Davidson, The harmonic representation
of U(p,q) and its connection with the generalized unit disk, Pacific J. Math. 129 (1987), §1 and
Prop. 2.2; G. B. Folland, Harmonic Analysis in Phase Space (1989), ch. 1, 4; H. Reiter, Metaplectic
Groups and Segal Algebras, LNM 1382 (1989).

This file: Derivative of oscillator representation on polynomial vectors is the quadratic
creation-annihilation operator. Real unitary dual pair on Fock space: unitarity, derivative,
positivity on harmonics. -/

open Finset Matrix Heisenberg.IsVacuum Norms.L2Operator

private lemma valueAt_polyVector_glOp_one {ι : Type} [Fintype ι] (ε : ι → ℤˣ) (a b : ι) :
    modelEval 0 (polyVector ε (glOp ε a b 1)) = -(1 - posProj ε) b a := by
  classical
  by_cases h : a = b
  · subst b
    by_cases ha : ε a = 1
    · simp [glOp, raiseOp, lowerOp, posProj, ha]
    · simp [glOp, raiseOp, lowerOp, vacVector, posProj, ha]
      change -(realVac (0 : ι → ℂ)) = -1
      simp [realVac]
  · by_cases ha : ε a = 1 <;> by_cases hb : ε b = 1 <;>
      simp [glOp, raiseOp, lowerOp, realVac, holCoord_eq, posProj, ha, hb, Ne.symm h]

private lemma modelEval_weilDeriv_one {ι : Type} [Fintype ι] (ε : ι → ℤˣ)
    (Y : Matrix ι ι ℂ) :
    modelEval 0 (polyVector ε (weilDeriv ε Y 1)) = -((1 - posProj ε) * Y).trace := by
  rw [trace_mul_comm (1 - posProj ε) Y]
  simp [weilDeriv, -valueAt_apply, valueAt_polyVector_glOp_one, Matrix.trace, Matrix.mul_apply,
    ← sum_neg_distrib, ← mul_neg, neg_sub]

private lemma differentiableAt_realWeil_polyVector {ι : Type} [Fintype ι]
    {ε : ι → ℤˣ} {γ : ℝ → USign ε} {Y : Matrix ι ι ℂ} (h0 : γ 0 = 1)
    (h : HasDerivAt (γ · |>.1.1) Y 0) (P : MvPolynomial ι ℂ) :
    DifferentiableAt ℝ (fun t ↦ realWeil (γ t) (polyVector ε P)) 0 := by
  have hd := hasDerivAt_det (by simp [h0]) ((h.const_mul (1 - posProj ε)).const_add (posProj ε))
  have hi := h.differentiableAt.inverse (by simp)
  have' := hd.differentiableAt.star.smul (((differentiableAt_superposition ε P (fun (a, b) (_,
    y) ↦ (a *ᵥ y + posProj ε *ᵥ (star y ᵥ* b - a *ᵥ y), -(star y ᵥ* b ⬝ᵥ a *ᵥ y) / 2))
    ..).restrictScalars ℝ).comp 0 (hi.prodMk hi.star))
  simpa [star_mulVec, weilRep_eq_integral, ← principalMinor_sign_eq_det, holCoord, realVac] using! this
  repeat fun_prop [mulVec, vecMul, dotProduct]
  repeat simp [star_trivial, *, smul_vecMul, field, ← smul_sub, holCoord]

private lemma oscillator_pairing_eq_zero {ι : Type} [Fintype ι] (ε : ι → ℤˣ)
    (B : MvPolynomial ι ℂ →ₗ⋆[ℂ] MvPolynomial ι ℂ →ₗ[ℂ] ℂ) (h1 : B 1 1 = 0)
    (e : ∀ j P Q, B Q (raiseOp ε j P) = ε j * B (lowerOp ε j Q) P ∧
      ε j * B Q (lowerOp ε j P) = B (raiseOp ε j Q) P) (P : MvPolynomial ι ℂ) :
    ∀ Q, B Q P = 0 := by
  apply P.induction_on <;> intros
  induction ‹_› using MvPolynomial.induction_on
  all_goals (try specialize e ‹_›; have := e 1; cases Int.units_eq_one_or (ε ‹_›)) <;> simp_all
    [MvPolynomial.C_eq_smul_one, -mul_eq_zero, mul_add, raiseOp, lowerOp, mul_comm, @eq_comm ℂ 0]

section

variable {ι : Type} [Fintype ι] {ε : ι → ℤˣ} {γ : ℝ → USign ε} {Y : Matrix ι ι ℂ}

private noncomputable def realWeilPolynomialDerivative
    (hD : ∀ P, DifferentiableAt ℝ (fun t ↦ realWeil (γ t) (polyVector ε P)) 0) :
    MvPolynomial ι ℂ →ₗ[ℂ] fockSpace ε :=
  ⟨⟨fun P ↦ deriv (fun t ↦ realWeil (γ t) (polyVector ε P)) 0, by
    intro P Q
    simp [hD]⟩, by
    intro c P
    simp only [map_smul, RingHom.id_apply]
    exact ((hD P).hasDerivAt.const_smul c).deriv⟩

private noncomputable def realWeilPairingError
    (Y : Matrix ι ι ℂ)
    (hD : ∀ P, DifferentiableAt ℝ (fun t ↦ realWeil (γ t) (polyVector ε P)) 0) :
    MvPolynomial ι ℂ →ₗ⋆[ℂ] MvPolynomial ι ℂ →ₗ[ℂ] ℂ :=
  (modelInner.toLinearMap₁₂ ∘ₛₗ polyVector ε).compl₂
    (realWeilPolynomialDerivative hD - polyVector ε ∘ₗ weilDeriv ε Y)

private lemma hasDerivAt_realWeil_pairing
    (hD : ∀ P, DifferentiableAt ℝ (fun t ↦ realWeil (γ t) (polyVector ε P)) 0)
    (Q P : MvPolynomial ι ℂ) :
    HasDerivAt (fun t ↦ fockMatrixCoeff (γ t) Q P)
      (modelInner (polyVector ε Q)
        (deriv (fun t ↦ realWeil (γ t) (polyVector ε P)) 0)) 0 :=
  (hD P).hasDerivAt.map_clm (modelInner (polyVector ε Q))

private lemma realWeilPairingError_vac (h0 : γ 0 = 1)
    (h : HasDerivAt (γ · |>.1.1) Y 0)
    (hD : ∀ P, DifferentiableAt ℝ (fun t ↦ realWeil (γ t) (polyVector ε P)) 0) :
    realWeilPairingError Y hD 1 1 = 0 := by
  have hd := hasDerivAt_det (by simp [h0]) ((h.const_mul (1 - posProj ε)).const_add (posProj ε))
  have hinner := (hasDerivAt_realWeil_pairing hD 1 1).unique (by
    simpa [principalMinor_sign_eq_det, h0] using! hd.inv)
  have hvalue : modelEval 0 (deriv (fun t ↦ realWeil (γ t) vacVector) 0) =
      -((1 - posProj ε) * Y).trace := by
    simpa only [polyVector_one, vacVector, modelInner_vacElem, ← valueAt_apply] using hinner
  simp [realWeilPairingError, realWeilPolynomialDerivative, hvalue, ← valueAt_apply,
    modelEval_weilDeriv_one]

private lemma realWeilPairingError_raise_lower (h0 : γ 0 = 1)
    (h : HasDerivAt (γ · |>.1.1) Y 0)
    (hD : ∀ P, DifferentiableAt ℝ (fun t ↦ realWeil (γ t) (polyVector ε P)) 0)
    (j : ι) (P Q : MvPolynomial ι ℂ) :
    realWeilPairingError Y hD Q (raiseOp ε j P) =
      ε j * realWeilPairingError Y hD (lowerOp ε j Q) P ∧
    ε j * realWeilPairingError Y hD Q (lowerOp ε j P) =
      realWeilPairingError Y hD (raiseOp ε j Q) P := by
  have hY := ((h.star.mul_const (diagonal _)).mul h).unique
    (funext (γ · |>.2) ▸ hasDerivAt_const ..)
  have hB := hasDerivAt_realWeil_pairing hD
  obtain ⟨hγ, a⟩ := (hasDerivAt_pi.1 <| hasDerivAt_pi.1 h ·),
    fockMatrixCoeff_raiseOp_lowerOp (γ 0)
  have e := ((hB Q _).prodMk ((hB ..).const_mul _)).unique ((funext fun t ↦ Prod.mk_inj.2
    (fockMatrixCoeff_raiseOp_lowerOp (γ t) ..)) ▸ (HasDerivAt.fun_sum fun _ _ ↦
    ((hγ _ j).mul_const _).mul (hB _ P)).prodMk (.fun_sum fun _ _ ↦ (hγ ..).star.mul (hB ..)))
  simp [h0, add_eq_zero_iff_eq_neg, ← ext_iff, forall_and] at hY e a
  simp [realWeilPairingError, realWeilPolynomialDerivative, canonical_commutation, e, hY,
    weilDeriv, glOp, DFunLike.ite_apply, apply_ite (DFunLike.coe _), mul_add, a.1, ← a.2,
    mul_sub, ← mul_assoc, mul_sum]
  ring_nf
  simp

/-- If γ is a curve in U(ε) with γ(0) = 1 whose matrix has derivative Y at 0, then t ↦
ω₀(γ(t))v_P has derivative v_Q in 𝓕 at 0, where Q is the polynomial `weilDeriv` ε Y P.

Known result: Bargmann–Fock model of the harmonic (oscillator) representation of U(p,q). -/
lemma hasDerivAt_realWeil (h0 : γ 0 = 1) (h : HasDerivAt (γ · |>.1.1) Y 0) P :
    HasDerivAt (fun t ↦ realWeil (γ t) (polyVector ε P)) (weilDeriv ε Y P) 0 := by
  have hD := differentiableAt_realWeil_polyVector h0 h
  have hzero := oscillator_pairing_eq_zero ε (realWeilPairingError Y hD)
    (realWeilPairingError_vac h0 h hD) (realWeilPairingError_raise_lower h0 h hD) P
  let f (t : ℝ) : fockSpace ε := realWeil (γ t) (polyVector ε P)
  let q : fockSpace ε := polyVector ε (weilDeriv ε Y P)
  let u : fockSpace ε := deriv f 0 - q
  let L : fockSpace ε →L⋆[ℂ] ℂ := (realInner (ε := ε)).flip u
  have hpoly (Q : MvPolynomial ι ℂ) : L (polyVector ε Q) = 0 := hzero Q
  have hL : ∀ w : fockSpace ε, L w = 0 :=
    isClosed_property (p := fun w ↦ L w = 0) denseRange_polyVector L.isClosed_ker hpoly
  have hu : u = 0 := eq_zero_of_modelInner_self (hL u)
  have heq : deriv f 0 = q := sub_eq_zero.mp hu
  have hd : HasDerivAt f (deriv f 0) 0 := (hD P).hasDerivAt
  exact hd.congr_deriv heq

end

open MvPolynomial ComplexOrder Kronecker MatrixOrder Fintype Algebra.TensorProduct
  NonUnitalStarAlgHom
variable {R C : Type} [Fintype R] [Fintype C] (ε : R → _) (ε' : C → _)

/-- The homomorphism (g, h) ↦ h ⊗ (g⁻¹)ᵀ, that is x ↦ hxg⁻¹ on R×C matrices, from U(ε′) × U(ε)
to the unitary group of the signs ε_rε′_c. -/
noncomputable def pairHom : USign ε' × USign ε →* USign (pairSign 1 ε ε') :=
  U.kron IsHermInvolution.mul_self (by simp [signMatrix, pairSign, diagonal]; aesop)

attribute [local simp] pairHom pairSign smul_smul kroneckerBilinear canonical_commutation

@[fun_prop] private lemma continuous_pairHom : Continuous (pairHom ε ε') := by
  rw [continuous_U_iff_matrix]
  change Continuous (fun p : USign ε' × USign ε => p.2.1.1 ⊗ₖ ((p.1⁻¹).1.1)ᵀ)
  fun_prop [kroneckerMap, Matrix.transpose]

/-- For g in U(ε′) and h in U(ε), the ℓ² operator norm of the matrix of x ↦ hxg⁻¹ is at most
‖g‖·‖h‖. -/
lemma norm_pairHom_le g h : ‖(pairHom ε ε' (g, h)).1.1‖ ≤ ‖g.1.1‖ * ‖h.1.1‖ := by
  let k := (kroneckerStarAlgEquiv R C ℂ).toStarAlgHom
  convert! norm_mul_le_of_le ((norm_apply_le (k.comp ⟨includeRight.comp (transposeAlgEquiv
    ..).symm.toAlgHom, ?_⟩) _).trans_eq (U.norm_inv g)) (norm_apply_le (k.comp ⟨includeLeft, ?_⟩) _)
  erw [← mul_kronecker_mul]; repeat aesop

variable {ε ε'} (f : USign ε →* USign ε') (γ : ℤ)

/-- For a homomorphism f: U(ε) → U(ε′) and an integer γ, the representation g ↦ det(g)^γ
ω₀(f(g)) of U(ε) on the Fock space of ε′. -/
@[simps] noncomputable def detTwist := MonoidHom.mk ⟨fun g ↦
  g.1.1.det ^ γ • realWeil (f g), by simp⟩ (by simp [mul_zpow, mul_comm])

variable {f γ}

/-- For a continuous homomorphism f: U(ε) → U(ε′) with ‖f(g)‖ ≤ a‖g‖, ε′ indexed by C, the Fock
representation g ↦ det(g)^γ ω(f(g)) is strongly continuous, of norm O(‖g‖^{|C|}), and
preserves the positive definite hermitian form ∫ c̄c′. -/
lemma isUnitaryRep_detTwist {a} (hn : ∀ {g}, ‖(f g).1.1‖ ≤ a * ‖g.1.1‖) (hf : Continuous f := by
  rw [continuous_U_iff_matrix]; fun_prop [kroneckerMap]) : IsUnitaryRep (Fintype.card C) (detTwist f
  γ) realInner := ⟨by simp; fun_prop (disch := simp), by simp [field, ← mul_zpow, RCLike.mul_conj],
  conj_modelInner, fun _ ↦ by simp_intro _ [modelInner_self]; positivity ∘ mt
  eq_zero_of_modelInner_self, _, fun _ ↦ by simp [norm_smul, weilRep]; grw [norm_integrated_flip_le,
  mul_comm, realAction, norm_realMultiplier_le, hn, mul_pow, mul_assoc]⟩

lemma isDerivedAction_detTwist {ρ} F (c : ℤˣ) (hρ : ρ.ρ =
  weilDeriv ε' ∘ₗ F + (γ : ℂ) • (traceLinearMap ..).smulRight 1) (h : ∀ Y, f (expU Y) =
  c • F (NormedSpace.exp (c • Y.1))) : IsDerivedAction (detTwist f γ) (polyVector ε') ρ :=
  fun _ _ ↦ by apply (((hasDerivAt_zpow ..).comp 0 (hasDerivAt_det _ (hasDerivAt_exp_smul_const
  ..))).smul (hasDerivAt_realWeil _ (by simpa [h, smul_comm c] using!
  (hasDerivAt_exp_smul_const ..).map_clm (.mk (c • F) (c • F).continuous_of_finiteDimensional)) _)).congr_deriv <;> aesop

/-- Suppose z and f(z) are positive definite, diag(d) commutes with f(z), and P ≠ 0 is killed by
∂_i∂_j whenever d_i = d_j and ε′_i ≠ ε′_j. Then ⟨v_P, π(z)v_P⟩ is a positive real, π being
the twisted action `detTwist` f γ. -/
lemma realInner_detTwist_pos {κ} (d : C → κ) {P z} : P ≠ 0 ∧ z.1.1.PosDef ∧ (f z).1.1.PosDef ∧ (∀ i
  j, d i ≠ d j → (f z).1 i j = 0) ∧ (∀ i j, d i = d j ∧ ε' i ≠ ε' j → pderiv i (pderiv j P) = 0) →
  0 < realInner (polyVector _ P) (detTwist f γ z P) := fun ⟨_, hz, hu, hd, hP⟩ ↦ by
  simp [zpow_pos hz.det_pos]
  have ⟨b, hb⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.1 (by simp [complexLinearPart,
    add_nonneg, apply_ite, conjugate_nonneg_of_nonneg, le_iff, hu.posSemidef, posProj] :
    0 ≤ complexLinearPart (f z)).posSemidef.inv.nonneg
  erw [← fockMatrixCoeff, fockMatrixCoeff_eq_realInner _ hd P hP P hP, hb, linSubst_mul,
    realInner_polyVector, map_linSubst, ← fockPairing_linSubst]
  exact mul_pos (inv_pos.2 (hu.submatrix (by simp)).det_pos) (fockPairing_star_self_pos ((congrArg
    (linSubst (complexLinearPart (f z)) ∘ linSubst b)).mt (by simpa [← linSubst_mul, ← hb])))

variable {ι} [Fintype ι] {η : ι → _} (T : FockDualPair ε ε' ι) (π :
  USign ε →* fockSpace η →L[ℂ] fockSpace η)

/-- π is a continuous unitary representation of U(ε) on Fock space, of norm O(‖g‖^{|R||C|}),
with derivative `oscRows` on polynomials, and ⟨v_P, π(z)v_P⟩ > 0 for z positive definite, P
≠ 0 satisfying `IsHarmonic`. -/
structure OscillatorRep where
  unitary_rep : IsUnitaryRep (Fintype.card ι) π realInner
  derives : IsDerivedAction π (polyVector η) T.oscRows
  inner_pos P z : P ≠ 0 → T.IsHarmonic P → z.1.1.PosDef → 0 < realInner P (π z P)

/-- Commuting representations π of U(ε) and π′ of U(ε′) on one Fock space, each a `OscillatorRep`:
π for the rows of T, π′ for the columns (`FockDualPair.swap`). -/
structure OscillatorPair π' extends OscillatorRep T π where
  column_rep : OscillatorRep T.swap π'
  commute g h : Commute (π g) (π' h)

/-- On the Fock space of R×C matrices with signs ε_rε′_c, the representations h ↦ (det h)^γ
ω(x ↦ hx) of U(ε) and g ↦ (det g)^γ′ ω(x ↦ xg⁻¹) of U(ε′) form a `OscillatorPair` with σ = 1 and
constants γ, γ′ + |R| (`FockDualPair.std`). -/
lemma oscillatorPair_detTwist {γ'} : OscillatorPair (.std ε ε' γ γ') (detTwist ((pairHom ..).comp
  (.inr ..)) γ) (detTwist ((pairHom ..).comp (.inl ..)) γ') := by use ⟨isUnitaryRep_detTwist
  (norm_pairHom_le ..) (hf := (continuous_pairHom ε ε').comp
    (continuous_const.prodMk continuous_id)), isDerivedAction_detTwist (kroneckerBilinear.flip 1) 1 (ext_linearMap _ ?_)
  ?_, fun _ _ _ _ _ ↦ realInner_detTwist_pos (·.2) ?_⟩, ⟨isUnitaryRep_detTwist ((norm_pairHom_le
  ..).trans_eq (by ring)) (hf := (continuous_pairHom ε ε').comp
    (continuous_id.prodMk continuous_const)), isDerivedAction_detTwist (-kroneckerBilinear 1 ∘ₗ (transposeLinearEquiv
  ..).1) (-1) (ext_linearMap _ ?_) ?_, fun _ _ _ _ _ ↦ realInner_detTwist_pos (·.1) ?_⟩ <;> simp_all
  [swap_oscRows_E, weilDeriv, LinearMap.ext_ring_iff, commute_iff_eq, mul_comm, ← map_mul, exp_neg,
  PosDef.kronecker, PosDef.one, sum_prod_type, single_apply, ite_and] <;> aesop (add simp [oscRows,
  add_comm, DFunLike.ext_iff, smul_eq_C_mul])

lemma principalMinor_kronecker_one g p [@DecidablePred (R × C) p] : principalMinor (g ⊗ₖ 1) p = ∏ c,
  principalMinor g (p ⟨·, c⟩) := by
  erw [kronecker_one, ← principalMinor_submatrix (.prodComm ..), principalMinor_blockDiagonal]; rfl

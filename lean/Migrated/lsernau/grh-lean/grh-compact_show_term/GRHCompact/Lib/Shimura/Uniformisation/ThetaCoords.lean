import GRHCompact.Lib.Shimura.GoodReduction.ThetaOrthogonality
import GRHCompact.Lib.Shimura.AbelianScheme.ThetaFamily

/-! Part of: Complex uniformisation of PEL abelian varieties; Appell–Humbert; finite class number
(known result; see Lib.Shimura.Uniformisation.AppellHumbert).

This file: Rigid objects: theta coordinates span sections; theta law over local rings.
Multiplication by nonzero a is an isogeny; counting torsion points over C. Line bundles with theta
coordinates: pull-back, product, translation, uniqueness in Appell-Humbert. -/

variable {E : Type} [Field E] [CMBase E] {D : PEL E} {Z : AlgebraicGeometry.Scheme}
  {τ : Z ⟶ AlgebraicGeometry.Spec (CommRingCat.of (NumberField.RingOfIntegers E))}
  {X : ThetaFamily D Z τ} {R : Type} [CommRing R]

/-- On every pull-back of x to a noetherian local ring B, global functions on the abelian scheme
are constant and the coordinates span H⁰(N) over B. -/
def ThetaObject.IsRigid (x : ThetaObject X (AlgebraicGeometry.Spec ⟨R⟩)) := ∀ ⦃B⦄ [CommRing B]
  [IsLocalRing B] [IsNoetherianRing B] ⦃y : ThetaObject X (AlgebraicGeometry.Spec ⟨B⟩)⦄ ⦃b⦄,
  y.IsPullbackAlong b x → HasConstFunctions y.groupScheme.hom ∧
  Submodule.span B (.range (coordSection y.isProjEmbedding.1)) = ⊤

lemma ThetaObject.obj_isThetaStructure (x : ThetaObject X (AlgebraicGeometry.Spec ⟨R⟩))
  [IsLocalRing R] : IsThetaStructure (D.lagrangian.addSubgroupOf _)
  (.comp x.levelPoints (AddSubgroup.inclusion D.T_le_levelTorsion)) x.isProjEmbedding.1
  (X.theta_law _ x.isGroupBaseChange).choose := Exists.choose_spec _

open Nat AddSubgroup AlgebraicGeometry CategoryTheory FractionalIdeal LinearMap NumberField
  Submodule MonoidalCategory Complex Finset LineBundle
section

variable {E : Type} [Field E] [NumberField E] {n : Type} [Fintype n]

/-- For a non-zero ideal I of O_E, the submodule of (𝔸_f / Ô)ⁿ killed by I has N(I)^|n|
elements, where N(I) is the absolute norm and |n| the size of the index set. -/
lemma card_torsionBySet_adelicTorsion {I : Ideal (𝓞 E)} (hI : I ≠ ⊥) :
    Nat.card (torsionBySet (𝓞 E) (_root_.AdelicTorsion E n) I) = I.absNorm ^ Fintype.card n := by
  classical
  -- Under `frameTorsionClass 1 : Eⁿ → AdelicTorsion E n`, onto with kernel `𝓞ⁿ`, the `I`-torsion is
  -- the image of `(I⁻¹)ⁿ`. So it is `(I⁻¹ ⧸ 𝓞)ⁿ`, and `I⁻¹ ⧸ 𝓞 ≃ 𝓞 ⧸ I`.
  let 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 E)) E := I
  have h𝔞 : 𝔞 ≠ 0 := coeIdeal_ne_zero.2 hI
  let J : 𝔞⁻¹.coeToSubmodule →ₗ[𝓞 E] E := 𝔞⁻¹.coeToSubmodule.subtype
  have h_comap : (torsionBySet (𝓞 E) (_root_.AdelicTorsion E n) I).comap (frameTorsionClass 1) =
      (J.compLeft n).range := by
    -- the class of `y` is killed by `I` iff `c * y i ∈ 𝓞` for all `c ∈ I` and `i`
    ext
    simp_rw [Submodule.mem_comap, mem_torsionBySet_iff, ← map_smul, ← mem_ker]
    simp [ker_frameTorsionClass_one, J, 𝔞, range_compLeft, mem_inv_iff h𝔞, Algebra.smul_def,
      mul_comm, forall_comm (α := n)]
  have h_index : (comap J 1).toAddSubgroup.index = I.absNorm := by
    -- `e : 𝔞⁻¹ ⧸ 1 ≃ 1 ⧸ 𝔞`, since `𝔞⁻¹ * 𝔞 = 1 * 1`
    let A : Submodule (𝓞 E) E := (𝔞⁻¹ : FractionalIdeal (nonZeroDivisors (𝓞 E)) E)
    let B : Submodule (𝓞 E) E := (1 : FractionalIdeal (nonZeroDivisors (𝓞 E)) E)
    let C : Submodule (𝓞 E) E := 𝔞
    have e : (↥A ⧸ B.comap A.subtype) ≃ₗ[𝓞 E] (↥B ⧸ C.comap B.subtype) :=
      quotientEquiv 𝔞⁻¹ 1 1 𝔞 (by simp [h𝔞]) (by simp [𝔞, mem_inv_iff h𝔞]) coeIdeal_le_one
        h𝔞 (inv_ne_zero h𝔞)
    let ι : 𝓞 E →+ E := AddSubgroupClass.subtype (integralClosure ℤ E)
    calc
      _ = (I.toAddSubgroup.map ι).relIndex (.map ι ⊤) := by
        -- `using!`: the index is the cardinality of the quotient only after unfolding
        -- `AddSubgroup.index` and the coercions of the fractional ideals
        simpa [ι, 𝔞, A, B, C] using! card_congr e.toEquiv
      _ = I.toAddSubgroup.relIndex ⊤ := relIndex_map_map_of_injective _ ⊤ Subtype.val_injective
      _ = I.absNorm := (relIndex_top_right _).trans (Ideal.absNorm_eq_index I).symm
  -- the torsion is `(I⁻¹)ⁿ` modulo the vectors in `𝓞ⁿ`, a subgroup whose index is a product
  calc Nat.card (torsionBySet (𝓞 E) (_root_.AdelicTorsion E n) I)
    _ = Nat.card (frameTorsionClass (E := E) (n := n) 1 ∘ₗ J.compLeft n).range := by
      rw [range_comp, ← h_comap, map_comap_eq_of_surjective frameTorsionClass_surjective]
    _ = (AddSubgroup.pi Set.univ fun _ : n ↦ (comap J 1).toAddSubgroup).index := by
      rw [← card_congr (quotKerEquivRange _).toEquiv, ker_comp, ker_frameTorsionClass_one]
      rfl
    _ = I.absNorm ^ Fintype.card n := by simp [index_pi, h_index]

end

variable {E : Type} [Field E] [CMBase E] {D : PEL E} {R : CommRingCat}
  {Z : AlgebraicGeometry.Scheme}
  {τ : Z ⟶ AlgebraicGeometry.Spec (CommRingCat.of (NumberField.RingOfIntegers E))}
  {X : ThetaFamily D Z τ} (y : ThetaObject X (Spec R)) [IsLocalRing R]

/-- On the abelian scheme of an object y over a local ring, multiplication by a non-zero element
a of O_E is finite, flat and surjective. -/
lemma ThetaObject.finite_flat_surjective_smul {a : 𝓞 E} (ha : a ≠ 0) :
  IsIsogeny (a • 𝟙 y.groupScheme) := by
  choose c e using Ideal.mem_span_singleton'.1 (Ideal.span {a}).absNorm_mem
  refine finite_flat_of_quasiFinite _ (@.of_comp _ _ _ _ (c • 𝟙 y.groupScheme).1 ?_) (@.of_comp _ _
    _ (c • 𝟙 y.groupScheme).1 _ ?_) <;> simp_all [← Over.comp_left, smul_smul, mul_comm,
    cast_smul_eq_nsmul,
    -cast_natAbs, IsAbelianScheme.nsmul_surjective, locallyQuasiFinite_of_pull_picClass
    y.isProjEmbedding _ (pull_nsmul_eq_sq_smul y.hasClassLaws.1 _)]

/-- Let A be the abelian variety of an object of the family over ℂ. Every injective O_E-linear
map (𝔸_f / Ô)ⁿ → A(ℂ) has all torsion points of A(ℂ) in its image. -/
lemma ThetaObject.exists_apply_eq_of_torsion (x : ThetaObject X (Spec ⟨ℂ⟩)) {f :
  _root_.AdelicTorsion E D.Index →ₗ[𝓞 E] 𝟙_ _ ⟶ x.groupScheme} (i : (⇑f).Injective) y : (∃ m ≠ 0,
  m • y = 0) → ∃ l, f l = y | ⟨m, hm, h⟩ => have c :=
    (x.isProjEmbedding.nonempty_uniformisation x.smoothOfRelativeDimension).some.card_torsion hm
  have := finite_of_card_ne_zero (c.trans_ne (by aesop))
  (((Subtype.map_injective (by simp_all [← map_nsmul, cast_smul_eq_nsmul])
    i).bijective_of_nat_card_le
    ((card_torsionBySet_adelicTorsion (I := Ideal.span {↑m}) (by simpa)).trans_ge (c.trans (by
    simp [↓Ideal.absNorm_span_natCast, finrank_eq_two_mul_card_infinitePlace, RingOfIntegers.rank,
      abelianDim, ↓Module.finrank_fin_fun]; ring)).le)).2 ⟨y, h⟩).rec (⟨·, congr($(·))⟩)

variable {O : Type} [CommRing O] [ValuativeArc O]
  {X : CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of O))} {ι κ V V' : Type}
  [FinComplexSpace V] [FinComplexSpace V'] {L : Submodule ℤ V} {B : LatticeForm L}
  {B' : LatticeForm L} {χ : V → ℂ} {χ' : V → ℂ} {θ : V → ι → ℂ} {θ' : V → κ → ℂ}
  {S : AlgebraicGeometry.Scheme} {e : V → (AlgebraicGeometry.Spec (CommRingCat.of ℂ) ⟶ S)}
  {N : LineBundle S ι} {M : LineBundle S κ} [AddObj X] (u : Uniformisation (O := O) X V)
  (h : @HasThetaCoords S ι V _ L e N B χ θ) (h' : HasThetaCoords (ι := κ) L e M B' χ' θ')

attribute [local simp, local grind] ofLinearComb IsHomogCoords atGeneric IsSection IsFrame

lemma Uniformisation.atGeneric_add a z : atGeneric u.expMap (z + a) =
  atGeneric u.expMap z ≫ (translation (u.expMap a)).1 := by simp [← Over.comp_left]

namespace HasThetaCoords

include h

lemma pull {S' L' e' f} F (he : ∀ z, e (F z) = e' z ≫ f) (hF : ∀ l ∈ L', F l ∈ L := by aesop) :
    @HasThetaCoords S' _ V' _ L' e' (N.pull f) (B.pullForm F) (χ ∘ F) (θ ∘ F) :=
  ⟨h.1.pull f, h.rec (by simp_all [isAppellHumbert_iff, riemannForm]),
  (h.3 · |>.imp (by fun_prop) (by aesop)), (he · ▸ h.4 _ :)⟩

/-- If θ gives theta coordinates of type (B, χ) for N along e, then the monomials of degree m in
θ give theta coordinates of type (mB, χ^m) for the m-th power of N. -/
lemma pow m : HasThetaCoords L e (N.pow m) (m • B) (χ ^ m) fun z i ↦ ∏ a, θ z (i a) := by
  have θ_diff (i : ι) : Differentiable ℂ fun z : V ↦ θ z i := (h.mem_thetaSpace i).1
  have θ_add (i : ι) (l : V) (hl : l ∈ L) (z : V) :
      θ (z + l) i = χ l * exp (B l z + B l l / 2) * θ z i := (h.mem_thetaSpace i).2 l hl z
  refine
    { isLinearSystem := by simp [IsLinearSystem.pi, LineBundle.pow, h.isLinearSystem]
      isAppellHumbert := h.isAppellHumbert.nsmul m
      mem_thetaSpace := fun i ↦ ⟨by fun_prop, ?_⟩
      hasFieldCoords := ?_ }
  · -- The rule under `L` of a product of `m` coordinates is the `m`-th power of the rule.
    simp +contextual [θ_add, prod_mul_distrib, ← exp_nsmul, mul_div, mul_pow]
  · -- The monomials are homogeneous coordinates of the point in the power of `N`.
    simp +contextual [landsIn_iInf, LineBundle.pow, prod_eq_zero_iff, h.hasFieldCoords ..,
      IsHomogCoords, prod_mul_distrib]

lemma pull_translate {f a} (he : ∀ z, e (z + a) = e z ≫ f) : HasThetaCoords L e (N.pull f) B
  (fun l ↦ χ l * B.riemannPhase l a) fun z i ↦ B.thetaShift a (θ · i) z := ⟨h.1.pull f,
  h.2.shift a, by simp [↓h.2.thetaShift_mem, h.3], (he · ▸ h.4 _ |>.smul (by simp))⟩

include h'

lemma mul : HasThetaCoords L e (N.mul M) (B + B') (χ * χ') fun z p ↦ θ z p.1 * θ' z p.2 := ⟨h.1.mul
  h'.1, h.2.add h'.2, fun _ ↦ thetaSpace.mul (h.3 _) (h'.3 _), fun _ ↦ (h.4 _).mul (h'.4 _)⟩

/-- Let e be holomorphic, and let θ, θ' be theta coordinates along e of N, M, of types (B, χ),
(B', χ') for L. A section w of N ⊗ M⁻¹, L-periodic along e, pulls back to Gθ'_a/θ_i where
θ_iθ'_a ≠ 0, for a theta function G of type (B − B', χ/χ'). -/
lemma exists_theta_of_isSection {w} (hw : (N.mul M.inv).IsSection w) (he : ∀ z,
  HolomorphicAt e z) (hL : ∀ᵉ (l ∈ L) (z) (i), w i
  _ (e (z + l)) = w i _ (e z) := by grind [atGeneric]) : ∃ G ∈ (B + -B').thetaSpace (χ * χ'⁻¹), ∀ i
  a z, θ z i ≠ 0 → θ' z a ≠ 0 → w (i, a) _ (e z) = G z * θ' z a / θ z i := by
  -- Put `G z = w q (e z) * θ z q.1 / θ' z q.2` for a chart `q` that contains `e z`. The cocycle
  -- rule for `w` makes this independent of `q`, so `G` is holomorphic; its transformation rule
  -- under `L` is the quotient of the rules for `θ` and `θ'`.
  have h_landsIn_iff (q : ι × κ) (z : V) :
      LandsIn (e z) ((N.mul M.inv).opens q) ↔ θ z q.1 ≠ 0 ∧ θ' z q.2 ≠ 0 := by
    simp [(h.hasFieldCoords z q.1).left, (h'.hasFieldCoords z q.2).left]
  obtain ⟨hw_regular, hw_cocycle⟩ := hw
  choose p hp using fun z : V ↦ (N.mul M.inv).exists_landsIn (e z)
  let G (z : V) : ℂ := w (p z) (CommRingCat.of ℂ) (e z) * θ z (p z).1 / θ' z (p z).2
  have G_eq (q : ι × κ) (z : V) (hq : LandsIn (e z) ((N.mul M.inv).opens q)) :
      G z = w q (CommRingCat.of ℂ) (e z) * θ z q.1 / θ' z q.2 := by
    obtain ⟨θp_ne, θ'p_ne⟩ := (h_landsIn_iff (p z) z).mp (hp z)
    obtain ⟨-, θ'q_ne⟩ := (h_landsIn_iff q z).mp hq
    -- The transition function is `θ z q.1 / θ z (p z).1 * (θ' z (p z).2 / θ' z q.2)`.
    simp [G, hw_cocycle (p z) q _ (e z) (hp z) hq,
      (h.hasFieldCoords z (p z).1).right q.1 θp_ne.isUnit,
      (h'.hasFieldCoords z q.2).right (p z).2 θ'q_ne.isUnit, field]
  have θ_add (i : ι) (l : V) (hl : l ∈ L) (z : V) :
      θ (z + l) i = χ l * exp (B l z + B l l / 2) * θ z i := (h.mem_thetaSpace i).2 l hl z
  have θ'_add (a : κ) (l : V) (hl : l ∈ L) (z : V) :
      θ' (z + l) a = χ' l * exp (B' l z + B' l l / 2) * θ' z a := (h'.mem_thetaSpace a).2 l hl z
  refine ⟨G, ⟨fun z ↦ ?_, fun l hl z ↦ ?_⟩, fun i a z hi ha ↦ ?_⟩
  · -- Near `z` the chart `p z` serves for all points.
    obtain ⟨h_near, h_analytic⟩ := he z (hw_regular (p z)) (hp z)
    obtain ⟨-, θ'p_ne⟩ := (h_landsIn_iff (p z) z).mp (hp z)
    have h_diff : DifferentiableAt ℂ
        (fun x : V ↦ w (p z) (CommRingCat.of ℂ) (e x) * θ x (p z).1 / θ' x (p z).2) z :=
      (h_analytic.differentiableAt.mul ((h.mem_thetaSpace (p z).1).1 z)).mul
        (((h'.mem_thetaSpace (p z).2).1 z).inv θ'p_ne)
    exact h_diff.congr_of_eventuallyEq (h_near.mono (G_eq (p z)))
  · -- The chart `p (z + l)` also contains `e z`, as `θ (z + l)` is a multiple of `θ z`.
    have h_chart : LandsIn (e z) ((N.mul M.inv).opens (p (z + l))) := by
      have h_ne : θ (z + l) (p (z + l)).1 ≠ 0 ∧ θ' (z + l) (p (z + l)).2 ≠ 0 :=
        (h_landsIn_iff _ _).mp (hp (z + l))
      rw [θ_add _ l hl, θ'_add _ l hl] at h_ne
      exact (h_landsIn_iff _ z).mpr (h_ne.imp right_ne_zero_of_mul right_ne_zero_of_mul)
    have h_factor : exp ((B + -B') l z + (B + -B') l l / 2) =
        exp (B l z + B l l / 2) / exp (B' l z + B' l l / 2) := by
      simp only [← exp_sub, _root_.add_apply, _root_.neg_apply]
      ring_nf
    rw [G_eq _ _ (hp (z + l)), G_eq _ z h_chart, hL l hl, θ_add _ l hl, θ'_add _ l hl, h_factor,
      Pi.mul_apply, Pi.inv_apply]
    ring
  · simp [G_eq (i, a) z ((h_landsIn_iff (i, a) z).mpr ⟨hi, ha⟩), hi, ha]

/-- Let N, M have theta coordinates θ, θ' of types (B, χ), (B', χ') for a full lattice L along a
holomorphic L-periodic e, and w trivialise N ⊗ M⁻¹. Then Riemann forms agree, χ = χ' on L,
and w_{ia}(e z) = c·exp((B(z,z) − B'(z,z))/2)·θ'_a(z)/θ_i(z) where both are non-zero, c
constant. -/
lemma riemannForm_eq_of_isFrame [IsFullRankLattice L] {w} (r : (N.mul M.inv).IsFrame w) (o : ∀ z,
  HolomorphicAt e z := by intro; apply (Uniformisation.immersive ..).1) (k : ∀ l ∈ L, ∀ z,
  e (z + l) = e z := by grind [atGeneric]) : B.riemannForm = B'.riemannForm ∧ (∀ l ∈ L, χ l =
  χ' l) ∧ ∃ c, ∀ i a z, θ z i ≠ 0 → θ' z a ≠ 0 → w (i, a) _ (e z) = c * exp ((B z z - B' z z) / 2) *
  θ' z a / θ z i := (h.exists_theta_of_isSection h' r.1 o).elim fun G H ↦ .imp_right
  (.imp_right (⟨G 0, ·⟩)) (by grind [by simpa using ((h.2.add h'.2.neg).eq_exp_of_ne_zero H.1 fun z
  ↦ by grind [(N.mul M.inv).exists_landsIn (e z), HasThetaCoords, landsIn_inf, mul_opens, inv_opens,
  isUnit_iff_ne_zero])])

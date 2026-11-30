import GRHCompact.Lib.Cohomology.ProjectiveLine.LineChernClass
import GRHCompact.Lib.Cohomology.ProperBaseChange.FieldExtension

/-! Part of: Proper base change; invariance under extension of algebraically closed fields (known
result; see Lib.Cohomology.ProperBaseChange.ProperBaseChange).

This file: Proper base change with supports: classes detected on geometric points, field-extension
invariance. -/

open AddEquiv CategoryTheory CommRingCat Function Ideal projLine MonoidalCategory

lemma isProperOver_projLinePow ι :
  IsProperOver ((zIsInitial.op.isTerminalObj uliftCoyoneda _).from (projLinePow ι)) := ⟨fun _ x y ↦
  ⟨⨆ i, span {HSub.hSub.uncurry (unimodularRow (x i) * (unimodularRow (y i)).swap)}, fun _ f ↦
  funext_iff.trans ((forall_congr' fun i ↦ ULift.up_inj.trans ((x i).1.out_eq ▸ (y i).1.out_eq ▸ by
  simp [Quotient.eq, projLineSetoid, unimodularRow])).trans iSup_le_iff.symm)⟩,
  of (FreeCommRing _), fun i ↦ ⟨⟦⟨.of (Sum.inl i), .of (.inr i)⟩⟧⟩, fun O x _ ↦ by
  choose u v e using fun i ↦ (x i).1.ind (motive := (∃ u v : O, ⟦⟨u, v⟩⟧ = ·)) fun a ↦ by
    obtain ⟨c, _⟩ | ⟨c, _⟩ := le_total (O.valuation a.2) ⟦_⟧ <;>
      [use 0, c; use c - 1, 1] <;> simp [Quotient.eq, projLineSetoid] <;> tauto
  use ofHom (FreeCommRing.lift (Sum.elim u v)), congr((⟨$(e · ▸ by simp)⟩))⟩

variable {A} [CommRing A] {D} [Category D] (g : D ⥤ TestOver A) {X} (I :
  IdealFamily (elementsProj (X ⊗ reprBy (of A)))) {ℓ : ℕ}

/-- For a test c over A and a prime P of c, the map of tests over A from c to its residue field
at P, as an object under c. -/
def residueTest (c : TestOver A) (P : PrimeSpectrum c.1) : Under c :=
  .mk (Y := ⟨.of A P.1.ResidueField, have := (c.2.exists_valuationSubring_atPrime
    P).1; isTest_of_preValuationRing⟩) ⟨CommAlg.homOfRingHom (algebraMap ..) (by tauto)⟩

/-- Each class in Extⁿ(ℤ[Hom(c, g(−))], F), c a test, vanishes at the residue fields of an open
set of primes, all primes only if zero; and maps of field tests induce bijections on these
groups. -/
def IsDetectedAtPoints F := (∀ c n x, let z := {P | H.map F (freeAb.map
    (g.whiskerLeft (reprMap (residueTest c P).hom))) n x = 0}; IsOpen z ∧ (z = .univ → x = 0)) ∧ ∀ V
  k (φ : V ⟶ k), IsField V.1 → IsField k.1 → IsCohomEquiv F (freeAb.map (g.whiskerLeft (reprMap φ)))

/-- From ideals I indexed by the points of X × Spec A in rings, the family assigning to a test B
over A and x ∈ X(B) the ideal of I at x and the structure map A → B. -/
def IdealFamily.pullToTests : IdealFamily (ringOf (testOfPoint A X)) :=
  I.whisker (sectionLift (ringOf (testOfPoint A X))
  ⟨(·.2, ⟨ofHom _⟩), fun f ↦ congr(⟨$(f.2), ⟨ofHom $(f.1.1.1.comp_algebraMap)⟩⟩)⟩)

/-- Proper base change: ℓ invertible in A, X proper over ℤ. On pairs (test over A, point of X),
if β from locally constant ℤ/ℓ-valued functions to F is bijective where I vanishes, and this
locus is dense for F, then F satisfies `IsDetectedAtPoints`. -/
lemma IdealFamily.isDetectedAtPoints_of_proper (I : IdealFamily _) [InvertsPrime A ℓ] {p} (hX :
  @IsProperOver X ⟨ℤ⟩ p) {F} (β : locConstAlong (testOfPoint A X) ⟶ F) (hβ : ∀ a,
  I.pullToTests.I a = ⊥ → Bijective (β a)) (hΓ : IsCohomDense F I.pullToTests.botLocus) :
  IsDetectedAtPoints (testOfPoint A X) F := by
  let W : Subfunctor (baseChangeOf p (zIsInitial.to (of A))) :=
    ⟨fun C => {x | I.I (.mk (obj := C) x.1) = ⊥}, fun f x ↦ @I.botLocus.map ⟨x.1⟩ _ ⟨f, rfl⟩ ⟨⟩⟩
  obtain ⟨h, T, a, ha⟩ := hX.baseChange (zIsInitial.to (of A))
  let s := W.ι ≫ fibreProd.snd ..
  have k {C} f := @I.2 ⟨a.1⟩ (.mk (obj := C) ((baseChangeOf ..).map f a).1) ⟨f, rfl⟩
  have hs : IsProperOver s := by
    refine ⟨(by convert h · ·.1 ·.1; exact Subtype.ext_iff), _, ⟨_, (k (ofHom
      _)).symm.trans (map_quotient_self _)⟩, ?_⟩
    intro K _ _ O z i
    obtain ⟨v, hv⟩ := ha O z.1 i
    have hz : I.I (.mk ((baseChangeOf p (zIsInitial.to (of A))).map
        (v ≫ ofHom O.subtype) a).1) = ⊥ := by
      rw [hv]
      exact z.2
    refine ⟨ofHom (Ideal.Quotient.lift _ _ fun _ b ↦
      Subtype.ext (((k _).trans hz).le (le_comap_map b))), ?_⟩
    exact Subtype.ext ((Functor.map_comp_apply ..).symm.trans hv)
  let κ : Comparison (locConstCoeff ⟨ZMod ℓ⟩) F := ⟨testOfPoint A X ⋙ TestOver.toTest A, β⟩
  let Wc (c : TestOver A) : PointFunctor := baseChangeOf s (ofHom (algebraMap A c.1))
  let U (c : TestOver A) : Subfunctor (testOfPoint A X ⋙ reprBy c) :=
    I.pullToTests.botLocus.preimage (toUnit (testOfPoint A X ⋙ reprBy c))
  let u (c : TestOver A) : (U c).toFunctor ⟶ κ.φ ⋙ testIncl ⋙ Wc c := by
    refine ⟨fun d ↦ ↾fun x ↦ ?_, ?_⟩
    · refine ⟨(⟨⟨(d.2, ⟨ofHom (algebraMap A d.1.1)⟩), ?_⟩, x.2⟩,
        ⟨ofHom x.1.1.1.1.toRingHom⟩), ?_⟩
      · apply ULift.ext
        exact zIsInitial.hom_ext _ _
      · apply ULift.ext
        exact CommRingCat.hom_ext x.1.1.1.1.comp_algebraMap.symm
    · intro d d' f
      apply ConcreteCategory.hom_ext
      intro x
      symm
      apply baseChangeOf.ext
      · exact Subtype.ext (baseChangeOf.ext f.2 f.1.1.1.2)
      · intro a
        rfl
  have t (c : TestOver A) : κ.IsBijective (freeAbMap (u c)) := by
    apply Comparison.HasUnivPoints.isBijective
    intro T y
    letI : Algebra A T.1 := y.1.1.1.1.2.1.1.toAlgebra
    let tA : TestOver A := ⟨.of A T.1, T.2⟩
    let b : (ringOf (𝟭 (TestOver A)) ⋙ X).Elements := .mk (obj := tA) y.1.1.1.1.1
    have hy (a : A) : y.1.2.1.1 (algebraMap A c.1 a) = algebraMap A tA.1 a :=
      (congrArg (fun z => z.down.hom a) y.2).symm
    let cToB : c ⟶ tA := ⟨CommAlg.homOfRingHom y.1.2.1.1 hy⟩
    have hyI : I.pullToTests.I b = ⊥ := y.1.1.2
    let bpt : (U c).toFunctor.obj b := ⟨⟨cToB⟩, hyI⟩
    refine ⟨b, bpt, 𝟙 T, ?_, ?_, .comp (hβ b hyI) bijective_id⟩
    · change (u c).app b bpt = (testIncl ⋙ Wc c).map (𝟙 T) y
      rw [Functor.map_id_apply]
      apply baseChangeOf.ext
      · apply Subtype.ext
        exact baseChangeOf.ext rfl (fun _ => rfl)
      · intro a
        rfl
    · intro D z f h
      let fRing : of T.1 ⟶ (ringOf (testOfPoint A X)).obj D := testIncl.map f
      have hAlg (a : A) : fRing.hom (algebraMap A tA.1 a) = algebraMap A D.obj.1 a :=
        (congrArg (fun x => x.1.1.1.1.2.1.hom a) h).symm
      let fTest : tA ⟶ D.obj := ⟨CommAlg.homOfRingHom fRing.hom hAlg⟩
      have hPt : (ringOf (𝟭 (TestOver A)) ⋙ X).map fTest b.val = D.val :=
        (congrArg (fun x => x.1.1.1.1.1) h).symm
      let hTest : b ⟶ D := ⟨fTest, hPt⟩
      refine ⟨hTest, ⟨?_, ?_⟩, ?_⟩
      · apply Subtype.ext
        apply ULift.ext
        apply ObjectProperty.hom_ext
        apply ConcreteCategory.hom_ext
        intro a
        exact (congrArg (fun x => x.1.2.1.1 a) h).symm
      · change (𝟙 T ≫ (show T ⟶ κ.φ.obj D from κ.φ.map hTest)) = f
        rw [Category.id_comp]
        rfl
      · intro g hg
        have he : (show T ⟶ κ.φ.obj D from κ.φ.map g) = f :=
          (Category.id_comp _).symm.trans hg.2
        apply Functor.Elements.Hom.ext
        apply ObjectProperty.hom_ext
        apply ConcreteCategory.hom_ext
        intro a
        exact congrArg (fun m : T ⟶ κ.φ.obj D => (testIncl.map m).hom a) he
  let e {c : TestOver A} {n : ℕ} :
      H (freeAb.obj (testOfPoint A X ⋙ reprBy c)) F n ≃+
        H (freeAb.obj (testIncl ⋙ Wc c)) (locConstCoeff ⟨ZMod ℓ⟩) n :=
    (ofBijective _ ((hΓ.preimage _).isCohomEquiv n)).trans (ofBijective _ (t c n)).symm
  have w {c k : TestOver A} (φ : c ⟶ k) (n : ℕ)
      (x : H (freeAb.obj (testOfPoint A X ⋙ reprBy c)) F n) :
      HV.map _ (baseChangeTransition s ((ringOf (𝟭 _)).map φ)
        (hom_ext φ.1.1.comp_algebraMap)) n (e x) =
          e (H.map F (freeAb.map ((testOfPoint A X).whiskerLeft (reprMap φ))) n x) := by
    refine (t k n).1 (.trans (κ.map_pull_eq_pull_map (a := freeAbMap (u c))
      (a' := freeAb.map (Subfunctor.fromPreimage _ ((testOfPoint A X).whiskerLeft (reprMap φ))))
      (by exact freeAb.hom_ext fun _ _ => rfl) n _).symm ?_)
    have h_pull_e {d : TestOver A} (y : H (freeAb.obj (testOfPoint A X ⋙ reprBy d)) F n) :
        κ.pull (freeAbMap (u d)) n (e y) = H.map F (freeAb.map (U d).ι) n y :=
      (ofBijective _ (t d n)).apply_symm_apply _
    refine (congrArg _ (h_pull_e x)).trans (Eq.trans ?_ (h_pull_e _).symm)
    rw [H.map_map, H.map_map]
    rfl
  refine ⟨fun c n x ↦ ?_, fun V k φ a b n ↦ ?_⟩
  · simpa only [← e.map_eq_zero_iff, ← w] using!
      hs.isOpen_zero_set_and_eq_zero (n := n) InvertsPrime.isUnit_prime ⟨of _, c.2⟩
        (a := ofHom (algebraMap A c.1)) (x := e x)
  · exact (Comparison.bijective_iff_of_comm_sq (w φ n) e.bijective e.bijective).2
      (hs.isCohomEquiv_field_extension InvertsPrime.isUnit_prime _ a b V.2.1 k.2.1 n)

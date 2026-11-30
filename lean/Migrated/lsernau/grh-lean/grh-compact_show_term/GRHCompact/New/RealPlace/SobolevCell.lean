import GRHCompact.New.RealPlace.BesselOrthonormal

/-! Part of: Real-place Bessel integrals: band limits, energy and open-cell bound (see
New.Filling.FillingData).

This file: Lower bound for Haar integral via open-cell double coset chart, explicit constant.
Unfolding bound over the Bessel unipotent group when frame entries stay bounded. Schur's bound read
at one section point, via Sobolev chain in derivative words. -/

attribute [-instance] MeasurableSingletonClass.toDiscreteMeasurableSpace

open MeasureTheory Measure Shape ENNReal Matrix.Norms.L2Operator Subgroup

set_option synthInstance.maxSize 999

/-- Let f ≥ 0 be measurable on G₁ and g = `gramDiscReal`, Ω = `Shape.openCell`, c_G =
`Shape.openCellConst`. If L ≤ ∫_Ω c_G g(Z)^{|κ|−1}
∫_H∫_{𝖴⁰}∫_{𝖴⁰} f(u k γ_Z (v h)⁻¹) du dv dh dZ for every k in H, then L ≤ ∫_{G₁} f. -/
lemma le_lintegral_of_gramSection {𝔰 : Shape} {f L} (hf : Measurable f) (h : ∀ k,
  L ≤ ∫⁻ Z in openCell, .ofReal (𝔰.openCellConst * gramDiscReal Z ^ (𝔰.k - 1)) * ∫⁻ h, ∫⁻ v, ∫⁻ u,
  f (u.1 * (embedH k * (gramSection Z * (v.1 * embedH h)⁻¹))) ∂besselHaar₀ ∂𝔰.besselHaar₀) :
  L ≤ ∫⁻ γ, f γ := have ⟨e, he, h_jac⟩ := @openCellChart_jacobian 𝔰
  (Haar.lintegral_chart_rotate_le e he
  (isOpen_openCell.measurableSet.prod .univ) (@openCellChart_injOn 𝔰) h_jac).exists.elim fun t e ↦
    by
  grw [← lintegral_mul_left_eq_self f (circleScalar t)⁻¹, ← e, ← one_mul L,
    ← (by simpa [cayleyDenom] using (lintegral_cayleyDensity_skewColumnEquiv 𝔰.k₀ 0 one_pos) :),
    ← lintegral_mul_const, h (cayleyChart 1 (skewColumnEquiv _ (‹_›, 0)))]
  simp (disch := first | finiteness | with_unfolding_all fun_prop) [volume_eq_prod _ (_ × _),
    openCellChart, ← prod_restrict, lintegral_prod, @lintegral_prod_symm 𝔰.UnipotentParams,
    lintegral_eq_cayleyChart, besselHaar₀, volU,
    lintegral_map, ← lintegral_const_mul, ← mul_assoc, ← ofReal_mul, ← ofReal_mul', openCellConst]
  rw [lintegral_lintegral_swap]; gcongr; simp [field]; repeat fun_prop

/-- Let w, φ ≥ 0 be measurable on G₁, w left `besselS`-invariant, ∫_{𝖴⁰} φ(uy)du ≤ K for all y,
and the frame matrix of s ∈ 𝖴 have entries ≤ R (R ≥ 1) whenever φ(y), φ(sy) ≠ 0. Then ∫φw ≤
K(2R)^{2(ϱ+1)²}∫_{𝖴∖G₁}w. -/
lemma lintegral_mul_le_of_frameMatrix_le {𝔰 : Shape} {w φ : 𝔰.G₁ → _} {K R} (hw : Measurable w)
  (hφ : Measurable φ) (hwU : besselS.FixesLeft w) (h : ∀ y, ∫⁻ u, φ (u * y) ∂𝔰.besselHaar₀ ≤
  K) (hR : ∀ y, φ y ≠ 0 → ∀ s ∈ besselU, φ (s * y) ≠ 0 → ∀ a b, ‖frameMatrix s a b‖ ≤ R) (h1 : 1 ≤
  R) : ∫⁻ y, φ y * w y ≤ K * .ofReal ((2 * R) ^ (2 * 𝔰.n ^ 2)) * ∫⁻ y, w y ∂besselQuotMeasure := by
  grw [← lintegral_orbitMeasure_lintegral (ν := 𝔰.besselHaar), ← lintegral_const_mul]; gcongr with y
  simp [Subgroup.smul_def, hwU]
  by_cases! e : ∀ u : besselU, φ (u.1 * y) = 0; simp [e]
  rw [lintegral_mul_const, ← lintegral_mul_right_eq_self _ e.choose, Shape.besselHaar,
    lintegral_map, lintegral_prod, ← setLIntegral_eq_of_support_subset
    (s := .pi ⊤ fun _ ↦ Metric.closedBall 0 R) fun x c p _ ↦ (not_forall.1
    (c ∘ lintegral_eq_zero_of_ae_eq_zero ∘ .of_forall)).elim fun u _ ↦ ?_]
  simp [mul_assoc]; grw [h, setLIntegral_const, mul_assoc]; gcongr; simp (disch := finiteness)
    [volume_pi, pow_mul, ← ENNReal.toReal_le_toReal]
  grw [Real.pi_le_four, Fintype.card_subtype_le]; simp [sq]; grind; bound
  simpa [frameMatrix_mul, liftUnitri_mem_besselU, mem_besselU0_iff.1, unitriMatrix, p.2] using
    hR _ e.choose_spec _ (mul_mem u.2.1 (liftUnitri_mem_besselU x)) (by simp_all [mul_assoc]) p.1.1
    p.1.2; repeat fun_prop

open Complex ComplexOrder Fintype Matrix Metric Real Set Norms.L2Operator

private abbrev GramSectionFiber (𝔰 : Shape) :=
  ↥(U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) × ↥(besselU0 : Subgroup 𝔰.G₁)

private noncomputable def gramSectionFiberMeasure (𝔰 : Shape) (c : ℝ) :
    Measure (GramSectionFiber 𝔰) :=
  ENNReal.ofReal (𝔰.openCellConst * c ^ (𝔰.k - 1)) • volume.prod 𝔰.besselHaar₀

private lemma norm_frameMatrix_le_of_cell {𝔰 : Shape} {P : ℝ} {s g : 𝔰.G₁}
    (hs : s ∈ besselU) (hg : IsBoundedInCell (realFrameGram g) P)
    (hsg : IsBoundedInCell (realFrameGram (s * g)) P) (a b : Fin 𝔰.n) :
    ‖frameMatrix s a b‖ ≤ P ^ 2 := by
  have hFrame : realFrameGram g * (realFrameGram (s * g))⁻¹ = (frameMatrix s)ᴴ := by
    rw [realFrameGram_eq_frameMatrix_mul g hs, mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hsg.1.1), mul_one]
  calc
    _ = ‖(realFrameGram g * (realFrameGram (s * g))⁻¹) b a‖ := by
      simp [hFrame]
    _ ≤ ‖realFrameGram g * (realFrameGram (s * g))⁻¹‖ := norm_apply_le_l2_opNorm b a
    _ ≤ P * P := norm_mul_le_of_le hg.2.2.1 hsg.2.1
    _ = P ^ 2 := (sq P).symm

private lemma lintegral_gramSection_le_of_fixesLeft {𝔰 : Shape} {P c : ℝ}
    (hP : 1 ≤ P) (hc : 0 < c) {Q : Set 𝔰.FrameMat} (hQ : MeasurableSet Q)
    (hdisc : ∀ Y ∈ Q, c ≤ gramDiscReal Y) (hcell : ∀ Y ∈ Q, IsBoundedInCell Y P)
    {w : 𝔰.G₁ → ℝ≥0∞} (hw : Measurable w) (hwInv : besselS.FixesLeft w) :
    ∫⁻ Y in Q, ∫⁻ ω : GramSectionFiber 𝔰,
      w (gramSection Y * (ω.2.1 * embedH ω.1)⁻¹) ∂gramSectionFiberMeasure 𝔰 c ≤
        ENNReal.ofReal ((2 * P ^ 2) ^ (2 * 𝔰.n ^ 2)) *
          ∫⁻ g, w g ∂besselQuotMeasure := by
  classical
  obtain ⟨χ, hχ, orbit⟩ := (@isUnimodularHaar_besselHaar₀ 𝔰).out
  simp only [Subgroup.smul_def, smul_eq_mul] at orbit
  let χQ : 𝔰.G₁ → ℝ≥0∞ := (realFrameGram ⁻¹' Q).indicator χ
  have hχQ : Measurable χQ := hχ.indicator (hQ.preimage (by fun_prop [frameGram]))
  have cellOfχQ (g : 𝔰.G₁) (h : χQ g ≠ 0) : IsBoundedInCell (realFrameGram g) P := by
    have hpre : g ∈ realFrameGram ⁻¹' Q := mem_of_indicator_ne_zero h
    exact hcell _ hpre
  have orbit_le (g : 𝔰.G₁) : ∫⁻ u, χQ (u.1 * g) ∂𝔰.besselHaar₀ ≤ 1 := by
    calc
      _ ≤ ∫⁻ u : (besselU0 : Subgroup 𝔰.G₁), χ (u.1 * g) ∂𝔰.besselHaar₀ :=
        lintegral_mono fun u ↦
          indicator_le_self (realFrameGram ⁻¹' Q) χ (u.1 * g)
      _ = 1 := orbit g
  have unfolded :=
    @lintegral_mul_le_of_frameMatrix_le 𝔰 w χQ 1 (P ^ 2) hw hχQ hwInv orbit_le
      (fun g hg s hs hsg ↦ norm_frameMatrix_le_of_cell hs (cellOfχQ g hg) (cellOfχQ _ hsg))
      (one_le_pow₀ hP (n := 2))
  let J (k : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) (Y : 𝔰.FrameMat) : ℝ≥0∞ :=
    ENNReal.ofReal (𝔰.openCellConst * gramDiscReal Y ^ (𝔰.k - 1)) * ∫⁻ h, ∫⁻ v, ∫⁻ u,
    (χQ * w) (u.1 * (embedH k * (gramSection Y * (v.1 * embedH h)⁻¹)))
      ∂𝔰.besselHaar₀ ∂𝔰.besselHaar₀
  have fiber (k : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) (Y : 𝔰.FrameMat) (hY : Y ∈ Q)
      (r : 𝔰.G₁) (hr : r ∈ (besselU0 ⊔ besselH : Subgroup 𝔰.G₁)) :
      ∫⁻ u, (χQ * w) (u.1 * (embedH k * (gramSection Y * r))) ∂𝔰.besselHaar₀ =
        w (gramSection Y * r) := by
    have hk : embedH k ∈ (besselU0 ⊔ besselH : Subgroup 𝔰.G₁) :=
      mem_sup_right (toBesselH_mem k)
    have integrand (u : (besselU0 : Subgroup 𝔰.G₁)) :
        (χQ * w) (u.1 * (embedH k * (gramSection Y * r))) =
          χ (u.1 * (embedH k * (gramSection Y * r))) * w (gramSection Y * r) := by
      have hu : u.1 ∈ (besselU0 ⊔ besselH : Subgroup 𝔰.G₁) := mem_sup_left u.2
      have gram_eq : realFrameGram (u.1 * (embedH k * (gramSection Y * r))) = Y := by
        rw [(realFrameGram_mul_invariant _ hu).1, (realFrameGram_mul_invariant _ hk).1,
          (realFrameGram_mul_invariant _ hr).2, realFrameGram_gramSection (hcell Y hY).1]
      have hpre : u.1 * (embedH k * (gramSection Y * r)) ∈ realFrameGram ⁻¹' Q := by
        simpa only [mem_preimage, gram_eq] using hY
      simp only [Pi.mul_apply, χQ, indicator_of_mem hpre]
      rw [hwInv _ (besselU0_sup_besselH_le_besselS hu),
        hwInv _ (besselU0_sup_besselH_le_besselS hk)]
    have hMeas : Measurable (fun u : (besselU0 : Subgroup 𝔰.G₁) ↦
        χ (u.1 * (embedH k * (gramSection Y * r)))) := hχ.comp (by fun_prop)
    exact (lintegral_congr integrand).trans (by rw [lintegral_mul_const _ hMeas, orbit, one_mul])
  have le_J (k : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) (Y : 𝔰.FrameMat) (hY : Y ∈ Q) :
      ∫⁻ ω : GramSectionFiber 𝔰,
        w (gramSection Y * (ω.2.1 * embedH ω.1)⁻¹) ∂gramSectionFiberMeasure 𝔰 c ≤ J k Y := by
    let f (ω : GramSectionFiber 𝔰) := w (gramSection Y * (ω.2.1 * embedH ω.1)⁻¹)
    have hprod := lintegral_prod_le (μ := volume) (ν := 𝔰.besselHaar₀) f
    have hpow : ENNReal.ofReal (𝔰.openCellConst * c ^ (𝔰.k - 1)) ≤
        ENNReal.ofReal (𝔰.openCellConst * gramDiscReal Y ^ (𝔰.k - 1)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le (hdisc Y hY) _)
        𝔰.openCellConst_pos.le)
    calc
      _ ≤ ENNReal.ofReal (𝔰.openCellConst * c ^ (𝔰.k - 1)) *
          ∫⁻ h, ∫⁻ v, f (h, v) ∂𝔰.besselHaar₀ := by
        rw [gramSectionFiberMeasure, lintegral_smul_measure, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left hprod zero_le
      _ ≤ ENNReal.ofReal (𝔰.openCellConst * gramDiscReal Y ^ (𝔰.k - 1)) *
          ∫⁻ h, ∫⁻ v, f (h, v) ∂𝔰.besselHaar₀ := mul_le_mul_of_nonneg_right hpow zero_le
      _ = J k Y := by
        unfold J
        apply congrArg (ENNReal.ofReal (𝔰.openCellConst * gramDiscReal Y ^ (𝔰.k - 1)) * ·)
        apply lintegral_congr
        intro h
        apply lintegral_congr
        intro v
        exact (fiber k Y hY _ (inv_mem (mul_mem (mem_sup_left v.2)
          (mem_sup_right (toBesselH_mem h))))).symm
  have Q_in_cell : Q ⊆ 𝔰.openCell := fun Y hY ↦ (hcell Y hY).1
  have hchart := le_lintegral_of_gramSection (hχQ.mul hw) fun k ↦
    (setLIntegral_mono' hQ (le_J k)).trans (lintegral_mono_set Q_in_cell)
  exact hchart.trans (by simpa only [one_mul, Pi.mul_apply] using unfolded)

private lemma conjugateEntry_smul {m E : Type*} [Fintype m] [AddCommMonoid E] [Module ℂ E]
    (X A Y : Matrix m m ℂ) {r : ℂ} (hr : r ≠ 0) (β : ℂ) (u : E) (a b : m) :
    (β * (X * A * Y) a b) • u =
      ∑ c, ∑ d, (r * A d c * (β * (X a d * Y c b / r))) • u := by
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  apply congrArg (fun z : ℂ ↦ z • u)
  field

private lemma sobolev_cell_factor_le {P M : ℝ} (h8 : 8 ≤ P) (hM₀ : 0 ≤ M) (hM : M ≤ P ^ 4)
    (n : ℕ) :
    ENNReal.ofReal ((2 / (P ^ 8)⁻¹ * (1 + (M * P ^ 112) ^ 2)) ^ (2 * n ^ 2)) *
        ENNReal.ofReal ((2 * P ^ 2) ^ (2 * n ^ 2)) * ENNReal.ofReal (P ^ (4 * n ^ 2)) ≤
      ENNReal.ofReal (P ^ (2000 * n ^ 2)) := by
  have h1 : 1 ≤ P := by linarith
  have hP₀ : 0 ≤ P := by linarith
  have hA : 2 / (P ^ 8)⁻¹ * (1 + (M * P ^ 112) ^ 2) ≤ P ^ 241 := by
    calc
      _ = 2 * P ^ 8 * (1 + (M * P ^ 112) ^ 2) := by rw [div_inv_eq_mul]
      _ ≤ 2 * P ^ 8 * (1 + (P ^ 4 * P ^ 112) ^ 2) := by gcongr
      _ = 2 * P ^ 8 * (1 + P ^ 232) := by rw [← pow_add, ← pow_mul]
      _ ≤ 2 * P ^ 8 * (P ^ 232 + P ^ 232) := by
        gcongr
        exact one_le_pow₀ h1
      _ = 4 * P ^ 240 := by ring
      _ ≤ P ^ 241 := by
        rw [pow_succ' P 240]
        exact mul_le_mul_of_nonneg_right (by linarith only [h8]) (pow_nonneg hP₀ _)
  have hB : 2 * P ^ 2 ≤ P ^ 3 := by
    rw [pow_succ' P 2]
    exact mul_le_mul_of_nonneg_right (by linarith only [h8]) (pow_nonneg hP₀ _)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (P ^ 241) ^ (2 * n ^ 2) * (P ^ 3) ^ (2 * n ^ 2) * P ^ (4 * n ^ 2) := by gcongr
    _ = P ^ (492 * n ^ 2) := by
      simp only [← pow_mul, ← pow_add]
      congr 1
      ring
    _ ≤ _ := pow_le_pow_right₀ h1 (Nat.mul_le_mul_right _ (by decide))

/-- Let F satisfy `HasSchurBound` with constants P ≥ 8r, D; let 𝗀 ≥ c > 0 and `IsBoundedInCell`
(bound P) hold within P⁻⁶ of Z; let φ be measurable, integrable, zero where ‖y‖ > P²⁰. Then
c_G c^{k−1} ∬ ‖∫ φ(y)F(γ_Z(uh)⁻¹y) dy‖² dh du ≤ P^{2000(ϱ+1)²} D ∫|φ|², over h ∈ U(κ), u ∈
𝖴⁰, ‖u‖ ≤ P²⁰. -/
lemma lintegral_gramSection_integral_le {𝔰 : Shape} {I} [Fintype I] {P c : ℝ} {D rep F}
  {Z : 𝔰.FrameMat} (hP : 8 * 𝔰.r ≤ P) (hV : HasSchurBound (I := I) F rep P D) (hc : 0 < c) (B : ∀
    {y}, y ∈ ball Z (P ^ 6)⁻¹ → c
  ≤ gramDiscReal y ∧ IsBoundedInCell y P) {φ : _ → ℂ} (hφ : Measurable φ) (hi : Integrable φ) (hφ' :
  ∀ y, φ y ≠ 0 → ‖y.1.1‖ ≤ P ^ 20) : ∫⁻ ω in {ω | ‖ω.2.1.1.1‖ ≤ P ^ 20}, ‖∫ y, φ y • F (gramSection
  Z * (ω.2.1 * embedH ω.1)⁻¹ * y)‖ₑ ^ 2 ∂ENNReal.ofReal (𝔰.openCellConst * c ^ (𝔰.k - 1)) •
  volume.prod 𝔰.besselHaar₀ ≤ .ofReal (P ^ (2000 * 𝔰.n ^ 2)) * D * ∫⁻ y, ‖φ y‖ₑ ^ 2 := by
  have hRank : (𝔰.r : ℝ) ≤ P := by linarith [show 0 ≤ (𝔰.r : ℝ) by positivity]
  simp [mul_comm] at hP; have ⟨h1, h8, _⟩ : 1 ≤ P ∧ 8 ≤ P ∧ |P| = P := by grind
  let e :=
    (basisOneI.smulTower (A := 𝔰.FrameMat) (stdBasis ..)).equivFun.symm.toContinuousLinearEquiv
  obtain ⟨he, he'⟩ : MeasurePreserving (Z + e ·) ∧ ∀ x, ‖e x‖ ≤ _ * (‖x‖ + ‖x‖) := by
    use (HasGaussianIntegral.measurePreserving e.1 ?_).add_left .., fun _ ↦ l2_opNorm_le_of_apply ?_
      <;> simp [e, ite_and, sum_prod_type, stdBasis_eq_single, Matrix.sum_apply, norm_le_pi_norm,
      ← sq, -norm_eq_abs, RCLike.norm_sq_eq_def, norm_add_le_of_le, single_apply]
  choose bg o bi bn _ using fun {y} h ↦ B (ball_half_subset y h (mem_ball_self (by bound)))
  set Q := ball Z _
  have hx {x} (h : x ∈ Icc 0 fun _ ↦ (P ^ 8)⁻¹) : Z + e x ∈ Q := by
    grw [add_mem_ball_iff_norm, he', ← dist_zero_right, dist_le_of_mem_pi_Icc h (by grind)]
    simp [*, field]; nlinarith
  let ψ := List.foldr (fun ((a, b), c, d) ψ y ↦ ψ y * (y⁻¹.1 a d * y.1 c b / P ^ 40)) φ
  choose _ hψ using (List.rec (by tauto) fun _ _ ⟨h, k⟩ ↦ ⟨h.mul (by fun_prop), fun y ↦
    (norm_mul_le_of_le (k y) le_rfl).trans ((em' (φ y = 0)).elim (by grw [norm_div, norm_mul,
    norm_apply_le_l2_opNorm, norm_apply_le_l2_opNorm, U.norm_inv, hφ' _ ·]; simp [*, field])
    (by simp [·]))⟩ : ∀ i, Measurable (ψ i) ∧ ∀ y, ‖ψ i y‖ ≤ ‖φ y‖)
  have iψ i := hi.mono (by fun_prop) (.of_forall (hψ i)); choose V v hW hd hs using hV
  let T i g y := ψ i y • V (i.map (·.1)) (g * y)
  let μ := gramSectionFiberMeasure 𝔰 c
  let hFinite : SFinite μ := by
    dsimp only [μ, gramSectionFiberMeasure]
    infer_instance
  let support : Set (GramSectionFiber 𝔰) := {ω | ‖ω.2.1.1.1‖ ≤ P ^ 20}
  let cube := Icc (0 : Fin 2 × Fin 𝔰.n × Fin 𝔰.n → ℝ) fun _ ↦ (P ^ 8)⁻¹
  let K := ENNReal.ofReal ((2 * P ^ 2) ^ (2 * 𝔰.n ^ 2)) *
    (ENNReal.ofReal (P ^ (4 * 𝔰.n ^ 2)) * D * ∫⁻ y, ‖φ y‖ₑ ^ 2)
  let f i x (ω : GramSectionFiber 𝔰) :=
    ∫ y, T i (gramSection (Z + e x) * (embedH ω.1⁻¹ * ω.2.1⁻¹)) y
  have hMeas i : Measurable ↿(f i) := by
    dsimp only [f, T]
    fun_prop
  have hSupport : MeasurableSet support := by
    exact measurableSet_le (by fun_prop) measurable_const
  have hderiv (ω : GramSectionFiber 𝔰) (h : ω ∈ support) i j x t
      (k : Function.update x j t ∈ cube) :
      ∃ a, HasDerivAt (fun s ↦ f i (Function.update x j s) ω) a t ∧
        ‖a‖ ≤ ∑ l, P ^ 112 * ‖f (l :: i) (Function.update x j t) ω‖ := by
    change ‖ω.2.1.1.1‖ ≤ P ^ 20 at h
    dsimp only [f]
    let p t := Z + e (Function.update x j t)
    let g t := gramSection (p t) * (embedH ω.1⁻¹ * ω.2.1⁻¹)
    choose! A hA' hA using fun {t} (q : p t ∈ Q) ↦ show ∃ A, HasDerivAt (g · |>.1.1) (g t * A) t ∧
        ‖P ^ 40 • A‖ ≤ P ^ 112 by
      have ⟨a, b⟩ := norm_sectionMatrix_le (o q) (by positivity) h8 fun _ k ↦
        (B (ball_half_subset _ q k)).2
      refine ⟨_, ((((gramSection_eventuallyEq (o q)).hasFDerivAt_iff.2
        (differentiableAt_sectionMatrix (o q)).hasFDerivAt
        ).comp_hasDerivAt _ ((e.hasFDerivAt.comp_hasDerivAt _ (hasDerivAt_update ..)).const_add Z)
        ).mul_const _).congr_deriv (by rw [Units.mul_inv_cancel_left]), ?_⟩
      grw [norm_smul, norm_mul_le, ← Subgroup.coe_inv, U.norm_inv, Subgroup.coe_mul, Units.val_mul,
        norm_mul_le, norm_mul_le, norm_embedH_mul, U.norm_inv, h, h, coe_gramSection,
        (fderiv ..).le_opNorm, e.coe_coe, he', a, b] <;> simp [Pi.norm_single, *, field]; nlinarith
    have s i j := (hW j).integrable_smul (iψ i)
    refine ⟨_, (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := fun t y ↦ ∑ l, (P ^ 40 •
      A) l.2.2 l.2.1 • T (l :: i) (g t) y) ((isOpen_ball.preimage (f := p) ?_).mem_nhds
      (hx k)) (.of_forall (by fun_prop)) ?_ ?_ (.of_forall fun y t ↦ (by grw [norm_sum_le,
      norm_smul_le, norm_apply_le_l2_opNorm, hA ·, norm_smul_le, (hW _).bounded.choose_spec])) ?_
      (.of_forall fun y t q ↦ .congr_deriv (.fun_const_smul _ (hd _ (g · * y) (y⁻¹ * A * y) _
      (by simpa [mul_assoc] using (hA' q).mul_const _))) ?_)).2, by
      grw [integral_finsetSum, norm_sum_le, congr(‖$(integral_smul ..)‖).le,
      norm_smul_le, norm_apply_le_l2_opNorm, hA (hx k)]; fun_prop⟩ <;> try fun_prop
    simp [-sum_sum_type, T, ψ, Finset.smul_sum, smul_smul, sum_prod_type]
    congr! 5
    have hP₀ : (P : ℂ) ^ 40 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (by linarith))
    exact conjugateEntry_smul (E := EuclideanSpace ℂ I) _ _ _ hP₀ _ _ _ _
  have hIntegral i (hi : i.length ≤ card (Fin 2 × Fin 𝔰.n × Fin 𝔰.n)) :
      ∫⁻ x in cube, ∫⁻ ω in support, ‖f i x ω‖ₑ ^ 2 ∂μ ≤ K := by
    let w (g : 𝔰.G₁) : ℝ≥0∞ := ‖∫ y, T i g y‖ₑ ^ 2
    let fiber (Y : 𝔰.FrameMat) : ℝ≥0∞ :=
      ∫⁻ ω : GramSectionFiber 𝔰, w (gramSection Y * (ω.2.1 * embedH ω.1)⁻¹) ∂μ
    have hw : Measurable w := by
      dsimp only [w, T]
      fun_prop
    have hwInv : besselS.FixesLeft w := by
      intro s hsg g
      exact congrArg (· ^ 2) ((hW _).enorm_integral_besselS_mul hsg (ψ i) g)
    have hlen : (i.map (·.1)).length ≤ 2 * 𝔰.n ^ 2 := by
      simpa only [List.length_map, Fintype.card_prod, Fintype.card_fin, ← sq] using hi
    have hPow : P ^ (2 * (i.map (·.1)).length) ≤ P ^ (4 * 𝔰.n ^ 2) :=
      pow_le_pow_right₀ h1 (by simpa only [← Nat.mul_assoc, show 2 * 2 = (4 : ℕ) by decide]
        using Nat.mul_le_mul_left 2 hlen)
    have hNorm : (∫⁻ y, ‖ψ i y‖ₑ ^ 2) ≤ ∫⁻ y, ‖φ y‖ₑ ^ 2 :=
      lintegral_mono fun y ↦ pow_le_pow_left' (eNorm_le_iff_norm_le.2 (hψ i y)) _
    have hquot :
        ∫⁻ g, w g ∂besselQuotMeasure ≤
          ENNReal.ofReal (P ^ (4 * 𝔰.n ^ 2)) * D * ∫⁻ y, ‖φ y‖ₑ ^ 2 := by
      refine (hs _ hlen _ (iψ i)).trans ?_
      grw [hPow, hNorm]
    have hle (x : Fin 2 × Fin 𝔰.n × Fin 𝔰.n → ℝ) :
        ∫⁻ ω in support, ‖f i x ω‖ₑ ^ 2 ∂μ ≤ fiber (Z + e x) := by
      simpa only [fiber, f, w, _root_.mul_inv_rev, map_inv] using
        (setLIntegral_le_lintegral (μ := μ) support
          (f := fun ω ↦ w (gramSection (Z + e x) * (ω.2.1 * embedH ω.1)⁻¹)))
    have hCube : cube ⊆ (Z + e ·) ⁻¹' Q := fun _ h ↦ hx h
    have hQm : MeasurableSet Q := measurableSet_ball
    have hfiber : Measurable fiber := by
      dsimp only [fiber]
      fun_prop
    calc
      _ ≤ ∫⁻ x in cube, fiber (Z + e x) :=
        setLIntegral_mono' (by simp [cube]) fun x _ ↦ hle x
      _ ≤ ∫⁻ x in (Z + e ·) ⁻¹' Q, fiber (Z + e x) := lintegral_mono_set hCube
      _ = ∫⁻ Y in Q, fiber Y := he.setLIntegral_comp_preimage hQm hfiber
      _ ≤ ENNReal.ofReal ((2 * P ^ 2) ^ (2 * 𝔰.n ^ 2)) * ∫⁻ g, w g ∂besselQuotMeasure :=
        lintegral_gramSection_le_of_fixesLeft (𝔰 := 𝔰) h1 hc hQm
          (fun _ hY ↦ bg hY)
          (fun Y hY ↦ (B (ball_half_subset Y hY (mem_ball_self (by bound)))).2) hw hwInv
      _ ≤ K := mul_le_mul_of_nonneg_left hquot zero_le
  have hSobolev := sobolev_chain (σ := μ.restrict support) (ε := (P ^ 8)⁻¹) (Λ := P ^ 112)
    (K := K) f hMeas (by positivity) (by bound)
    (ae_restrict_of_forall_mem hSupport hderiv) hIntegral
  calc
    _ = ∫⁻ ω in support, ‖f [] 0 ω‖ₑ ^ 2 ∂μ := lintegral_congr fun ω ↦ by
      simp [f, T, ψ, v, _root_.mul_inv_rev, map_inv]
    _ ≤ _ := hSobolev
    _ ≤ _ := by
      let L := (𝔰.BesselIndex × 𝔰.BesselIndex) × 𝔰.BesselIndex × 𝔰.BesselIndex
      have hL : (card L : ℝ) ≤ P ^ 4 := by
        calc
          _ = (𝔰.r : ℝ) ^ 4 := by simp only [L, Fintype.card_prod, Nat.cast_mul]; ring
          _ ≤ _ := pow_le_pow_left₀ (by positivity) hRank 4
      have hFactor := sobolev_cell_factor_le h8 (show 0 ≤ (card L : ℝ) by positivity) hL 𝔰.n
      have hProduct := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFactor
        (show 0 ≤ D from zero_le)) (show 0 ≤ ∫⁻ y, ‖φ y‖ₑ ^ 2 from zero_le)
      simpa only [K, L, mul_assoc, Fintype.card_prod, Fintype.card_fin, ← sq] using hProduct

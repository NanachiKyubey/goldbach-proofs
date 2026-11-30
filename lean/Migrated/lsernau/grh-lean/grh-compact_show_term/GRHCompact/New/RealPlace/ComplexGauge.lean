import GRHCompact.New.RealPlace.LevelGauge
import GRHCompact.Lib.DiscreteSeries.Bruhat.ComplexFloorMeasure
import GRHCompact.New.Filling.StableCells
import GRHCompact.New.RealPlace.SobolevCell

/-! Part of: Tower method: pairings of kernels bounded floor by floor (see
New.RealPlace.LocalTheorem).

This file: Tower measure at C is Haar with constant bound; level and gauge at C. -/

open Fin Sum Complex ComplexOrder ENNReal EuclideanSpace Filling Fintype Level Matrix MeasureTheory
  Metric ProbabilityTheory Real Set Shape Size WithLp Fin.NatCast MeasureTheory.Measure
  Norms.L2Operator

/-- The numerical hypotheses at a real place: ρ = b^(6n+2) ≥ 8r with b ≥ 2, |κ| = s + 3n + 2 ≥
n⁷, s > 10⁹n³ and ϱ ≥ 10⁸. Here ϱ counts the hyperbolic planes of the `Shape`, n = ϱ + 1, κ
indexes the basis of the summand X₀ and r is the rank of the whole space. -/
structure RealPlaceSizes (𝔰 : Shape) ρ s (b : ℝ) where
  rho_eq : ρ = b ^ (6 * 𝔰.n + 2)
  eight_mul_r_le_rho : 8 * 𝔰.r ≤ ρ
  k_eq : 𝔰.k = s + 3 * 𝔰.n + 2
  mul_cube_lt_s : 10 ^ 9 * 𝔰.n ^ 3 < s
  pow_seven_le_k : 𝔰.n ^ 7 ≤ 𝔰.k
  ten_pow_le_varrho : 10 ^ 8 ≤ 𝔰.ϱ
  two_le_b : 2 ≤ b

variable {𝔰 ρ s b} (hF : RealPlaceSizes 𝔰 ρ s b) {L : ℝ}

/-- The level at ℂ: Haar probability measure on U(X₀), g = 1, the open Euclidean ball of radius
1/4, the box of elements of operator norm ≤ ρ, all positions. -/
@[simps toHyperbolicBasis θ measureH g 𝔅 boxSet
  positions] noncomputable def RealPlaceSizes.complexLevel :
  Level {i // i ≠ 𝔰.k₀} (𝔰.middleGram (1 : ℂ)) 0 := by
  refine ⟨complexBasis 𝔰, cellLaw 𝔰.ϱ ∗ₘ volume.map embedH, volume.map embedH, 1, toLp 2 ⁻¹'
    Metric.ball 0 4⁻¹, {x | ‖x.1.1‖ ≤ ρ}, .univ, ⟨ae_mem_mconv ?_ ?_, map_orbitPoint_cellLaw_top
    ?_⟩, ?_, ?_, ⟨isOpen_ball.preimage (by fun_prop), ?_, ((PiLp.antilipschitzWith_toLp 2
    _).isBounded_preimage isBounded_ball).isCompact_closure⟩, isCompact_U_norm_le _, .univ⟩ <;>
    simp +contextual (disch := with_unfolding_all first | fun_prop | exact measurableSet_floorGroup)
    [↓ae_map_iff, cellChart_mem, embedH_mem_floorGroup, prob_le_one, hF.k_eq]
  intro _ _ h; erw [(exists_toBesselH_eq h).choose_spec, ← map_dirac,
    ← map_mconv_monoidHom (toBesselH 𝔰 1), mconv_dirac, map_mul_right_eq_self]; fun_prop

/-- A chosen constant λ in [0, ∞] such that the measure 𝖬 of the level at ℂ is λ times the Haar
measure of G₁. -/
noncomputable def RealPlaceSizes.haarRatio :=
  (exists_eq_smul_haar volume hF.complexLevel.isMulRightInvariant_groupMeasure).choose

private lemma haarRatio_density_rearrange {a b c d e : ℝ≥0∞} :
    a * b * (c * d) * e ≤ b * (e * c * (a * d)) :=
  le_of_eq (by ac_rfl)

set_option maxHeartbeats 1000000 in
/-- For the level at ℂ, λ = `RealPlaceSizes.haarRatio` has 0 < λ < ∞, 𝖬 = λ·dy, ∫ f d(θ_n ∗ ⋯ ∗ θ₀)
= λ∫_{𝖴\G₁} f for measurable left 𝖴-invariant f ≥ 0, and λ·vol U(k)/vol U(r) ≤ 1, k = |κ|. -/
lemma RealPlaceSizes.haarRatio_spec : (hF.haarRatio ≠ 0 ∧ hF.haarRatio ≠ ∞) ∧
  hF.complexLevel.groupMeasure = hF.haarRatio • ℙ ∧ (∀ f, Measurable f → besselU.FixesLeft f → ∫⁻ g,
  f g ∂hF.complexLevel.upperMeasure 0 = hF.haarRatio * ∫⁻ g, f g ∂besselQuotMeasure) ∧ .ofReal
  (volU 𝔰.k / volU 𝔰.r) * hF.haarRatio ≤ 1 := by
  obtain ⟨s, e : _ = hF.haarRatio • _, _, g, _, eg, ig⟩ := isCompact_U_norm_le (J := 𝔰.J₁) 2,
    (exists_eq_smul_haar volume hF.complexLevel.isMulRightInvariant_groupMeasure).choose_spec,
    hF.k_eq, @exists_chart_ascConv_cellLaw 𝔰 𝔰.n
  have w l : l ≤ 𝔰.ϱ → descConv hF.complexLevel.floorMeasure 0 𝔰.n =
    ascConv cellLaw l ∗ₘ descConv hF.complexLevel.floorMeasure l (𝔰.ϱ - l + 1) ∗ₘ
    ascConv complexPlace.heisenbergMeasure l := l.rec (by simp [ascConv]) fun l ih h ↦ by
    rw [ih, descConv_floorMeasure_succ, ascConv, ascConv_heisenbergMeasure_succ]
    delta cellLaw cellChart cellDensity; simp [Place.weylLaw, mconv_assoc,
      ← pow_mul]; all_goals grind
  have n := by simpa [stackMeasure_zero_eq, ascConv, ascConv_heisenbergMeasure_eq_besselHaar] using
    e
  suffices _ from ⟨⟨(by simp [·, stackMeasure_ne_zero] at e), (by simp [·] at this)⟩, e,
    fun F f j ↦ by simpa using (identDistrib_orbitMeasure_of_unfold (.id _) (.comp ⟨measurable_mul,
    n⟩ (.comp (.prod ⟨by fun_prop, rfl⟩
    (.id _)) measurePreserving_swap)) f measurable_id (j _ ·.2)).lintegral_eq.symm, this⟩
  -- one test function is enough: the indicator f of a ball
  rw [← ENNReal.mul_le_mul_iff_left (measure_sublevel_ne_zero volume) s.measure_ne_top, one_mul,
    ← lintegral_indicator_one s.measurableSet, ← smul_eq_mul, mul_smul,
    ← lintegral_smul_measure, ← n, ← map_inv_eq_self besselHaar, descConv_succ, w _ le_rfl]
  set f := @indicator _ ℝ≥0∞ _ _ 1
  have : Measurable f := by measurability
  have j h k g : f (embedH h * (embedH k * g)⁻¹) = f g := by
    simp [f, indicator, ↓U.norm_inv, ↓norm_embedH_mul, -_root_.mul_inv_rev]
  refine le_lintegral_of_gramSection ‹_› fun k ↦ (lintegral_indicator_le ..).trans' ?_
  erw [← lintegral_bruhat_coords, lintegral_mconv_symm]
  simp [descConv, floorMeasure, ← mconv_assoc, ascConv_heisenbergMeasure_eq_besselHaar, besselHaar,
    ← ascConv.eq_2, ← lintegral_const_mul']
  simp (disch := with_unfolding_all fun_prop) only [ig, lintegral_mconv, lintegral_map]
  refine lintegral_le_const (.of_forall fun t ↦ lintegral_mono_ae
    ((ae_all_iff.2 (ae_eval_ne _ · 0)).mono fun c z ↦ ?_))
  by_cases! h : ‖c (last _)‖ ≤ 1; simp [cellDensity, prod_univ_castSucc, *]
  have D x h b := @(((measurePreserving_conj_bessel mem_besselU0_iff_apply
    besselS_le_normalizer_besselU0 (mem_besselS.2 ⟨_, liftUnitri_mem_besselU x, _, toBesselH_mem h,
    rfl⟩)).mul_left 𝔰.besselHaar₀ ⟨_,
    (besselS_le_normalizer_besselU0 (mem_unitriGroup_of_mem_besselU (liftUnitri_mem_besselU x)) _).1
    (unipotentOf_mem_besselU0 b)⟩).comp (measurePreserving_inv _)).lintegral_comp
  have e := by simpa using eg (.mk0 _ <| z ·)
  have Z γ (v : realFrameGram γ = realFrameGram (g c)) x y :
    realFrameGram ((liftUnitri x)⁻¹ * γ * liftUnitri y) = (unitriMatrix x)ᴴ * Matrix.diagonal
    c * unitriMatrix y := by simp [↓frameGram_inv_mul_mul, ↓frameGram_weylElem_mul,
    realFrameGram_cellChart, cellChart_mem, liftUnitri_mem_besselU, ← init_def, *]
  have B x y := congr($((frameDisc_frameGram_besselU_mul (liftUnitri_mem_besselU x)
    (liftUnitri_mem_besselU y) 1).trans (e ▸ frameDisc_weylElem_mul cellChart_mem 1)).re)
  simp only [Z, realFrameGram_cellChart h, RCLike.star_def, mul_conj'] at B; norm_cast at B
  have o x y := mem_openCell_iff.2 ((B x y).trans_gt (by simpa [-Units.coe_prod]))
  simp [lintegral_const_mul', ← mul_assoc, row, gramDiscReal, B, o]
  gcongr 1; clear * - h
  simp (disch := bound) [cellDensity, prod_univ_castSucc, ENNReal.ofReal_mul', openCellConst,
    pow_add, ← norm_prod, Finset.prod_pow]
  simp only [← ofReal_norm, norm_prod, ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ norm_nonneg _),
    mul_pow, ← pow_mul]
  exact haarRatio_density_rearrange
  erw [@lintegral_lintegral_swap (_ × _)]; gcongr with w
  repeat erw [lintegral_prod]
  gcongr with x; rw [lintegral_lintegral_swap, lintegral_prod]; gcongr 1 with y
  obtain ⟨q, p, b, r, e⟩ := exists_eq_mul_gramSection_mul (o x y) (Z (embedH w⁻¹ * g c * embedH t⁻¹)
    (by simp [realFrameGram_mul_invariant, Subgroup.mem_sup_right]) ..)
  rw [← D y (r * w⁻¹) b]; gcongr 1
  rw [← D x (p * k⁻¹) q]
  simp [← j (r * w⁻¹) (p * k⁻¹) (_ * a.1⁻¹), eq_inv_mul_of_mul_eq e]; group; rfl
  all_goals fun_prop (disch := exact isOpen_openCell.measurableSet)

instance :
  hF.complexLevel.groupMeasure.IsHaarMeasure := by simp [hF.haarRatio_spec, IsHaarMeasure.smul]

attribute [-instance] Finset.Subtype.fintype Finset.fintypeCoeSort

attribute [local simp ←] ofReal_coe_nnreal ENNReal.ofReal_mul ENNReal.ofReal_pow dotProduct_mulVec

attribute [local simp] star_mulVec MeasureTheory.volume_pi_closedBall Size.vecsOfSize inclMatrix
  pi_norm_le_iff_of_nonneg

/-- The polydisc of radius `r` in `ι → ℂ` has volume `(π r²) ^ card ι`. -/
private lemma volume_closedBall_pi_complex {ι : Type} [Fintype ι] {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall (0 : ι → ℂ) r) = ENNReal.ofReal ((π * r ^ 2) ^ card ι) := by
  rw [MeasureTheory.volume_pi_closedBall _ hr, ofReal_pow (by positivity), ofReal_mul pi_pos.le,
    ofReal_pow hr, ← NNReal.coe_real_pi, ofReal_coe_nnreal, mul_comm]
  simp only [Complex.volume_closedBall, Finset.prod_const, Finset.card_univ]

open Classical in
/-- Let `Q` be a unitary matrix and `D` a nonempty set of indices. Send `u` to the squared length of
the coordinates in `D` of `Qᴴ u` and to the other coordinates. This carries Lebesgue measure to the
product of Lebesgue measure and the measure on `r > 0` with density
`sphereDensity #D r / 2 = π ^ #D r ^ (#D - 1) / (#D - 1)!`. -/
private lemma measurePreserving_normSq_prod_compl {ι : Type} [Fintype ι]
    (Q : unitaryGroup ι ℂ) (D : Finset ι) [Nonempty D] :
    MeasurePreserving
      (fun u : ι → ℂ ↦ (‖star (fun i : D ↦ (Q.valᴴ *ᵥ u) i) ⬝ᵥ fun i : D ↦ (Q.valᴴ *ᵥ u) i‖,
        fun i : {i : ι // i ∉ D} ↦ (Q.valᴴ *ᵥ u) i))
      volume
      (((volume.restrict (Ioi 0)).withDensity fun r : ℝ ↦
        ENNReal.ofReal (sphereDensity (card D) r / 2)).prod volume) := by
  have hQ : Q.valᴴ ∈ Matrix.unitaryGroup ι ℂ := (star Q).2
  have hDet : star (Q.valᴴ).det * (Q.valᴴ).det = 1 :=
    Unitary.star_mul_self_of_mem (det_of_mem_unitary hQ)
  have h_unitary : MeasurePreserving (fun u : ι → ℂ ↦ Q.valᴴ *ᵥ u) volume volume :=
    complexPlace.measurePreserving_mulVec Q.valᴴ hDet
  have h_split : MeasurePreserving
      (fun w : ι → ℂ ↦ (fun i : D ↦ w i, fun i : {i : ι // i ∉ D} ↦ w i)) volume volume := by
    have h_pi := volume_preserving_piEquivPiSubtypeProd (fun _ : ι ↦ ℂ) (· ∈ D)
    rwa [Subsingleton.elim (Subtype.fintype (· ∈ D)) inferInstance] at h_pi
  exact ((measurePreserving_normSq_sphereDensity.prod (.id _)).comp h_split).comp h_unitary

/-- If the entries of `u` have modulus at most `R` and `Q` is unitary, then the entries of `Qᴴ u`
have modulus at most `card ι * R`. -/
private lemma norm_unitary_conjTranspose_mulVec_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (Q : unitaryGroup ι ℂ) {R : ℝ} {u : ι → ℂ} (hu : ∀ i : ι, ‖u i‖ ≤ R) (i : ι) :
    ‖(Q.valᴴ *ᵥ u) i‖ ≤ card ι * R := by
  calc ‖(Q.valᴴ *ᵥ u) i‖ ≤ ∑ k : ι, ‖star (Q.val k i) * u k‖ := norm_sum_le _ _
    _ ≤ ∑ _k : ι, 1 * R := by
        gcongr with k
        grw [norm_mul, norm_star, entry_norm_bound_of_unitary Q.2, hu k]
    _ = card ι * R := by simp

/-- The integral of `(36 / r) ^ s` over `0 < r ≤ R` against the density
`sphereDensity (s + 1) r / 2 = π ^ (s + 1) r ^ s / s!` is at most `4 * 3 ^ 144 * R`. -/
private lemma setLIntegral_inv_pow_sphereDensity_le (s : ℕ) (R : ℝ) :
    ∫⁻ r : ℝ in Iic R, (ENNReal.ofReal (r / 36))⁻¹ ^ s
        ∂(volume.restrict (Ioi 0)).withDensity
          (fun r : ℝ ↦ ENNReal.ofReal (sphereDensity (s + 1) r / 2)) ≤
      ENNReal.ofReal (4 * 3 ^ 144) * ENNReal.ofReal R := by
  have integrand_le (r : ℝ) (hr : 0 < r) : ENNReal.ofReal (sphereDensity (s + 1) r / 2) *
      (ENNReal.ofReal (r / 36))⁻¹ ^ s ≤ ENNReal.ofReal (4 * 3 ^ 144) := by
    rw [← ofReal_inv_of_pos (by positivity), ← ofReal_pow (by positivity),
      ← ofReal_mul (by positivity)]
    apply ofReal_le_ofReal
    calc sphereDensity (s + 1) r / 2 * (r / 36)⁻¹ ^ s = π * ((π * 36) ^ s / s.factorial) := by
          simp only [sphereDensity, Nat.add_sub_cancel, inv_div, div_pow, mul_pow, pow_succ]
          field
      _ ≤ 4 * ((4 * 36) ^ s / s.factorial) := by gcongr <;> exact pi_le_four
      _ ≤ 4 * rexp (4 * 36) := by grw [pow_div_factorial_le_exp _ (by norm_num) s]
      _ = 4 * rexp 1 ^ 144 := by norm_num [exp_one_pow]
      _ ≤ 4 * 3 ^ 144 := by grw [exp_one_lt_three]
  rw [restrict_withDensity measurableSet_Iic, restrict_restrict measurableSet_Iic, Iic_inter_Ioi]
  calc _ ≤ ∫⁻ r : ℝ in Ioc 0 R, ENNReal.ofReal (sphereDensity (s + 1) r / 2) *
          (ENNReal.ofReal (r / 36))⁻¹ ^ s :=
        lintegral_withDensity_le_lintegral_mul _ (by fun_prop) _
    _ ≤ ∫⁻ _r : ℝ in Ioc 0 R, ENNReal.ofReal (4 * 3 ^ 144) :=
        setLIntegral_mono' measurableSet_Ioc fun r hr ↦ integrand_le r hr.1
    _ = ENNReal.ofReal (4 * 3 ^ 144) * ENNReal.ofReal R := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero]

/-- Let n = ϱ+1, |ι| = s+1+3n ≤ L, L ≥ 4, and rank C ≤ 3n. Some matrix O with orthonormal
columns has CO = 0 and, for all j, the integral of (36/|Oᴴu|²)^s over the u in ℂ^ι with all
|u_i| ≤ L^j is at most L^{198n(j+1)}. -/
lemma exists_orthonormal_ker_lintegral_le {m ι : Type} [Fintype m] [Fintype ι] (C : Matrix m ι ℂ)
  (hCard : card ι = s + 1 + 3 * 𝔰.n) (h4 : 4 ≤ L) (hRank : C.rank ≤ 3 * 𝔰.n) (c : card ι ≤ L) : ∃ (D :
  Finset ι) (O : Matrix ι D ℂ), C * O = 0 ∧ Oᴴ * O = 1 ∧ ∀ j, ∫⁻ u in {u | ∀ i, ‖u i‖ ≤ L ^ j},
  (.ofReal (‖star (Oᴴ *ᵥ u) ⬝ᵥ Oᴴ *ᵥ u‖ / 36))⁻¹ ^ s ≤ (.ofReal L ^ 2) ^ (99 * 𝔰.n * (j + 1)) := by
  classical
  have H := C.isHermitian_conjTranspose_mul_self; let Q := H.eigenvectorUnitary
  have hNonzero := H.rank_eq_card_non_zero_eigs
  rw [rank_conjTranspose_mul_self, Fintype.card_subtype] at hNonzero
  have hSplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
    (fun i ↦ H.eigenvalues i = 0)
  have hEnough : s.succ ≤ ({i | H.eigenvalues i = 0} : Finset ι).card := by
    rw [Finset.card_univ, ← hNonzero] at hSplit
    omega
  obtain ⟨D, hD, d⟩ := Finset.exists_subset_card_eq hEnough
  have hEig (i : ↥D) : H.eigenvalues i.1 = 0 := (Finset.mem_filter.1 (hD i.2)).2
  set O : Matrix ι D ℂ := Q.1.submatrix id (↑)
  have hCO : C * O = 0 := (conjTranspose_mul_self_mul_eq_zero ..).1
    (ext fun a i ↦ congr($(H.mulVec_eigenvectorBasis i) a).trans (by simp [hEig i]))
  have hO : Oᴴ * O = 1 := by
    ext a b
    exact congr($(Q.2.1) a b).trans (by simp)
  refine ⟨D, O, hCO, hO, fun j ↦ ?_⟩
  have : Nonempty D := (D.card_pos.1 (by omega)).coe_sort
  have hL_pos : 0 < L := by linarith
  let μ : Measure ℝ :=
    (volume.restrict (Ioi 0)).withDensity fun r ↦ ENNReal.ofReal (sphereDensity (s + 1) r / 2)
  let Φ (u : ι → ℂ) : ℝ × ({i : ι // i ∉ D} → ℂ) :=
    (‖star (Oᴴ *ᵥ u) ⬝ᵥ Oᴴ *ᵥ u‖, fun i ↦ (Q.valᴴ *ᵥ u) i)
  have h_coord (u : ι → ℂ) : Oᴴ *ᵥ u = fun i : D ↦ (Q.valᴴ *ᵥ u) i := rfl
  have hΦ : MeasurePreserving Φ volume (μ.prod volume) := by
    simpa only [Φ, μ, h_coord, card_coe, d] using measurePreserving_normSq_prod_compl Q D
  let R : ℝ := L * (L * L ^ j) ^ 2
  let B : Set ({i : ι // i ∉ D} → ℂ) := closedBall 0 (L * L ^ j)
  have box_subset : {u : ι → ℂ | ∀ i : ι, ‖u i‖ ≤ L ^ j} ⊆ Φ ⁻¹' Iic R ×ˢ B := by
    intro u hu
    have coord_le (i : ι) : ‖(Q.valᴴ *ᵥ u) i‖ ≤ L * L ^ j := by
      grw [norm_unitary_conjTranspose_mulVec_le Q hu i, c]
    refine ⟨?_, mem_closedBall_zero_iff.2
      ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ coord_le i)⟩
    calc ‖star (Oᴴ *ᵥ u) ⬝ᵥ Oᴴ *ᵥ u‖ = ∑ i : D, ‖(Q.valᴴ *ᵥ u) i‖ ^ 2 := by
          rw [star_dot_self_eq_norm_sq, norm_pow, norm_real, norm_norm, norm_sq_eq, h_coord]
      _ ≤ ∑ _i : D, (L * L ^ j) ^ 2 := by
          gcongr with i
          exact coord_le i
      _ = D.card * (L * L ^ j) ^ 2 := by simp
      _ ≤ L * (L * L ^ j) ^ 2 := by grw [D.card_le_univ, c]
  have hB : volume B = ENNReal.ofReal ((π * (L * L ^ j) ^ 2) ^ (3 * 𝔰.n)) := by
    have h_compl : card {i : ι // i ∉ D} = 3 * 𝔰.n := by simp [hCard, d]
    rw [volume_closedBall_pi_complex (by positivity), h_compl]
  have const_le : 4 * 3 ^ 144 * R * (π * (L * L ^ j) ^ 2) ^ (3 * 𝔰.n) ≤
      (L ^ 2) ^ (99 * 𝔰.n * (j + 1)) := by
    have h3 : 3 ≤ L := by linarith
    have h_exp : 145 + (2 * j + 3) * (3 * 𝔰.n + 1) ≤ 2 * (99 * 𝔰.n * (j + 1)) := by
      nlinarith only [Nat.succ_pos 𝔰.ϱ, show 𝔰.n = 𝔰.ϱ + 1 from rfl]
    calc 4 * 3 ^ 144 * R * (π * (L * L ^ j) ^ 2) ^ (3 * 𝔰.n)
        ≤ L * L ^ 144 * R * (L * (L * L ^ j) ^ 2) ^ (3 * 𝔰.n) := by
          gcongr
          exact pi_le_four.trans h4
      _ = L ^ (145 + (2 * j + 3) * (3 * 𝔰.n + 1)) := by
          simp only [R]
          ring
      _ ≤ L ^ (2 * (99 * 𝔰.n * (j + 1))) := pow_le_pow_right₀ (by linarith) h_exp
      _ = (L ^ 2) ^ (99 * 𝔰.n * (j + 1)) := pow_mul ..
  calc
    _ ≤ ∫⁻ u in Φ ⁻¹' Iic R ×ˢ B, (ENNReal.ofReal ((Φ u).1 / 36))⁻¹ ^ s :=
      lintegral_mono_set box_subset
    _ = ∫⁻ p in Iic R ×ˢ B, (ENNReal.ofReal (p.1 / 36))⁻¹ ^ s ∂μ.prod volume :=
      hΦ.setLIntegral_comp_preimage (f := fun p ↦ (ENNReal.ofReal (p.1 / 36))⁻¹ ^ s)
        (measurableSet_Iic.prod measurableSet_closedBall) (by fun_prop)
    _ = (∫⁻ r in Iic R, (ENNReal.ofReal (r / 36))⁻¹ ^ s ∂μ) * volume B := by
      rw [← prod_restrict, lintegral_prod_symm _ (by fun_prop)]
      change (∫⁻ _y in B, ∫⁻ r in Iic R, (ENNReal.ofReal (r / 36))⁻¹ ^ s ∂μ) = _
      rw [lintegral_const, Measure.restrict_apply_univ]
    _ ≤ ENNReal.ofReal (4 * 3 ^ 144) * ENNReal.ofReal R * volume B := by
      grw [setLIntegral_inv_pow_sphereDensity_le]
    _ ≤ (ENNReal.ofReal L ^ 2) ^ (99 * 𝔰.n * (j + 1)) := by
      rw [hB, ← ofReal_mul (by positivity), ← ofReal_mul (by positivity), ← ofReal_pow hL_pos.le,
        ← ofReal_pow (by positivity)]
      exact ofReal_le_ofReal const_le

lemma RealPlaceSizes.ten_le (hF : RealPlaceSizes 𝔰 ρ s b) : 4 ≤ ρ :=
  hF.eight_mul_r_le_rho.trans' (by simp; bound)

private lemma flatChart_volume_factor_le {L : ℝ} (h4 : 4 ≤ L) (m j ϱ : ℕ) (hm : m ≤ ϱ) :
    2 ^ 2 * (L ^ j) ^ 2 * π ^ 2 * ((L ^ j) ^ 2 * π) ^ (m + m) ≤
      (L ^ 2) ^ (99 * (ϱ + 1) * (j + 1)) := by
  have h1 : 1 ≤ L := by linarith
  have hπ : π ≤ L := pi_le_four.trans h4
  have h2 : (2 : ℝ) ≤ L := by linarith
  have hExp : 2 + j * 2 + 2 + (j * 2 + 1) * (m + m) ≤ 2 * (99 * (ϱ + 1) * (j + 1)) := by
    calc
      _ ≤ 2 + j * 2 + 2 + (j * 2 + 1) * (ϱ + ϱ) := by gcongr
      _ ≤ _ := by nlinarith only [Nat.zero_le (j * ϱ)]
  calc
    _ ≤ L ^ 2 * (L ^ j) ^ 2 * L ^ 2 * ((L ^ j) ^ 2 * L) ^ (m + m) := by gcongr
    _ = L ^ (2 + j * 2 + 2 + (j * 2 + 1) * (m + m)) := by
      rw [← pow_mul, ← pow_succ, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    _ ≤ L ^ (2 * (99 * (ϱ + 1) * (j + 1))) := pow_le_pow_right₀ h1 hExp
    _ = _ := pow_mul ..

private lemma norm_dot_scaled_projection {ι d : Type*} [Fintype ι] [Fintype d]
    [DecidableEq d] (O : Matrix ι d ℂ) (hO : Oᴴ * O = 1)
    {u : ι → ℂ} {r t : ℂ} (hr : star (Oᴴ *ᵥ u) ⬝ᵥ Oᴴ *ᵥ u = r) (hr₀ : r ≠ 0)
    (ht : ‖t‖ ≤ |√‖r‖| / 9) :
    ‖star (O *ᵥ (t / r) • Oᴴ *ᵥ u) ⬝ᵥ O *ᵥ (t / r) • Oᴴ *ᵥ u‖ ≤ (9 : ℝ)⁻¹ ^ 2 := by
  let w := O *ᵥ (t / r) • Oᴴ *ᵥ u
  change ‖star w ⬝ᵥ w‖ ≤ _
  have hAdj (z : ι → ℂ) (v : d → ℂ) :
      star z ⬝ᵥ O *ᵥ v = star (Oᴴ *ᵥ z) ⬝ᵥ v := by
    rw [star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]
  have hBack : Oᴴ *ᵥ w = (t / r) • Oᴴ *ᵥ u := by
    rw [show w = O *ᵥ (t / r) • Oᴴ *ᵥ u from rfl, mulVec_mulVec, hO, one_mulVec]
  have hr_pos : 0 < ‖r‖ := norm_pos_iff.2 hr₀
  calc
    _ = ‖star (t / r) * (t / r * r)‖ := by
      change ‖star w ⬝ᵥ O *ᵥ (t / r) • Oᴴ *ᵥ u‖ = _
      rw [hAdj, hBack, star_smul, smul_dotProduct, dotProduct_smul, hr, smul_eq_mul, smul_eq_mul]
    _ = ‖t‖ ^ 2 / ‖r‖ := by
      rw [div_mul_cancel₀ t hr₀, norm_mul, norm_star, norm_div]
      ring
    _ ≤ (|√‖r‖| / 9) ^ 2 / ‖r‖ := by gcongr
    _ = _ := by
      rw [div_pow, sq_abs, sq_sqrt hr_pos.le]
      field

private lemma norm_sq_mulVec_of_fixed {𝔰 : Shape} {d : Type*} [Fintype d] [DecidableEq d]
    (g : 𝔰.G₁) (e : Matrix 𝔰.BesselIndex d ℂ) (he : eᴴ * (𝔰.J₁ * e) = 1) (w : d → ℂ)
    (hFix : 𝔰.J₁ *ᵥ g.1.1 *ᵥ e *ᵥ w = g.1.1 *ᵥ e *ᵥ w) :
    ‖toLp 2 (g.1.1 *ᵥ e *ᵥ w)‖ ^ 2 = ‖star w ⬝ᵥ w‖ := by
  calc
    _ = ‖star (g.1.1 *ᵥ e *ᵥ w) ⬝ᵥ g.1.1 *ᵥ e *ᵥ w‖ := by
      rw [star_dot_self_eq_norm_sq, norm_pow, norm_real, norm_norm]
    _ = ‖star (g.1.1 *ᵥ e *ᵥ w) ⬝ᵥ 𝔰.J₁ *ᵥ g.1.1 *ᵥ e *ᵥ w‖ := by rw [hFix]
    _ = ‖star (e *ᵥ w) ⬝ᵥ 𝔰.J₁ *ᵥ e *ᵥ w‖ := by rw [U.form_mulVec_mulVec]
    _ = _ := by simp [he]

private lemma volume_closedBall_eq_ofReal_pi_mul_sq {R : ℝ} (hR : 0 ≤ R) :
    volume (closedBall (0 : ℂ) R) = ENNReal.ofReal (π * R ^ 2) := by
  rw [Complex.volume_closedBall, ← ENNReal.ofReal_pow hR, ← ofReal_coe_nnreal, NNReal.coe_real_pi,
    ← ENNReal.ofReal_mul (by positivity), mul_comm]

private lemma inv_volume_le_of_closedBall_subset {W : Set ℂ} {q : ℝ} (hq : 0 < q)
    (hW : closedBall 0 (√q / 9) ⊆ W) : (volume W)⁻¹ ≤ (ENNReal.ofReal (q / 36))⁻¹ := by
  refine ENNReal.inv_le_inv.2 ?_
  calc
    ENNReal.ofReal (q / 36) ≤ ENNReal.ofReal (π * (√q / 9) ^ 2) := by
      rw [div_pow, sq_sqrt hq.le]
      apply ofReal_le_ofReal
      calc
        q / 36 ≤ 3 * (q / 9 ^ 2) := by
          norm_num
          linarith only [hq]
        _ ≤ π * (q / 9 ^ 2) := mul_le_mul_of_nonneg_right pi_gt_three.le (by positivity)
    _ = volume (closedBall (0 : ℂ) (√q / 9)) := (volume_closedBall_eq_ofReal_pi_mul_sq (by positivity)).symm
    _ ≤ volume W := measure_mono hW

private lemma volume_le_of_subset_closedBall {W : Set ℂ} {q : ℝ} (hq : 0 < q)
    (hW : W ⊆ closedBall 0 (3 / √q)) : volume W ≤ (ENNReal.ofReal (q / 36))⁻¹ := by
  calc
    volume W ≤ volume (closedBall (0 : ℂ) (3 / √q)) := measure_mono hW
    _ = ENNReal.ofReal (π * (3 / √q) ^ 2) := volume_closedBall_eq_ofReal_pi_mul_sq (by positivity)
    _ = ENNReal.ofReal (9 * π / q) := by
      rw [div_pow, sq_sqrt hq.le]
      congr 1
      ring
    _ ≤ ENNReal.ofReal (36 / q) := ofReal_le_ofReal
      (div_le_div_of_nonneg_right (by linarith only [pi_le_four]) hq.le)
    _ = (ENNReal.ofReal (q / 36))⁻¹ := by rw [← ofReal_inv_of_pos (by positivity), inv_div]

private lemma complexLevel_closePairs_form_sub_le (hF : RealPlaceSizes 𝔰 ρ s b)
    {z z' : (𝔰.BesselIndex → ℂ) × (𝔰.BesselIndex → ℂ)}
    (hz : z ∈ hF.complexLevel.closePairs) (hz' : z' ∈ hF.complexLevel.closePairs) :
    ‖(hF.complexLevel.g⁻¹ : ℂˣ) * (star z.1 ⬝ᵥ 𝔰.J₁ *ᵥ z'.1 -
      star z.2 ⬝ᵥ 𝔰.J₁ *ᵥ z'.2)‖ ≤ 1 / 3 := by
  have pair_bounds {p : (𝔰.BesselIndex → ℂ) × (𝔰.BesselIndex → ℂ)}
      (hp : p ∈ hF.complexLevel.closePairs) :
      ‖toLp 2 p.1‖ ≤ 4⁻¹ ∧ ‖toLp 2 p.2‖ ≤ 2⁻¹ := by
    have h₁ : ‖toLp 2 p.1‖ < 4⁻¹ := by
      simpa only [RealPlaceSizes.complexLevel_𝔅, mem_preimage, mem_ball, dist_zero_right] using hp.1
    have hd : ‖toLp 2 p.1 - toLp 2 p.2‖ < 4⁻¹ := by
      simpa only [RealPlaceSizes.complexLevel_g, inv_one, Units.val_one, one_smul,
        RealPlaceSizes.complexLevel_𝔅, mem_preimage, mem_ball, dist_zero_right, toLp_sub] using hp.2
    refine ⟨h₁.le, ?_⟩
    calc
      ‖toLp 2 p.2‖ = ‖toLp 2 p.1 - (toLp 2 p.1 - toLp 2 p.2)‖ := by
        congr 1
        abel
      _ ≤ ‖toLp 2 p.1‖ + ‖toLp 2 p.1 - toLp 2 p.2‖ := norm_sub_le _ _
      _ ≤ 2⁻¹ := by linarith only [h₁, hd]
  have form_le (u v : 𝔰.BesselIndex → ℂ) :
      ‖star u ⬝ᵥ 𝔰.J₁ *ᵥ v‖ ≤ ‖toLp 2 u‖ * ‖toLp 2 v‖ := by
    rw [dotProduct_comm]
    exact norm_inner_J₁_le (v := toLp 2 u) (w := toLp 2 v)
  obtain ⟨h₁, h₂⟩ := pair_bounds hz
  obtain ⟨h₁', h₂'⟩ := pair_bounds hz'
  simp only [RealPlaceSizes.complexLevel_g, inv_one, Units.val_one, one_mul]
  grw [norm_sub_le, form_le, form_le, h₁, h₁', h₂, h₂']
  norm_num

private lemma complexLevel_projection_volume_bounds (hF : RealPlaceSizes 𝔰 ρ s b)
    {W : Set ({i // i ≠ 𝔰.k₀} → ℂ)} {u : {i // i ≠ 𝔰.k₀} → ℂ} {q : ℝ} (hq : 0 < q)
    (h_disc : closedBall 0 (√q / 9) ⊆ (star u ⬝ᵥ ·) '' W) :
    (volume ((star u ⬝ᵥ ·) '' W))⁻¹ ≤ (ENNReal.ofReal (q / 36))⁻¹ ∧
      volume {c : ℂ | ∀ w ∈ W, ∃ z ∈ hF.complexLevel.closePairs, ∃ z' ∈ hF.complexLevel.closePairs,
        star (c • u) ⬝ᵥ w = hF.complexLevel.g⁻¹ *
          (star z.1 ⬝ᵥ 𝔰.J₁ *ᵥ z'.1 - star z.2 ⬝ᵥ 𝔰.J₁ *ᵥ z'.2)} ≤ (ENNReal.ofReal (q / 36))⁻¹ := by
  refine ⟨inv_volume_le_of_closedBall_subset hq h_disc, volume_le_of_subset_closedBall hq ?_⟩
  intro c hc
  have hRadius : 0 ≤ √q / 9 := by positivity
  have h_mem : (↑(√q / 9) : ℂ) ∈ closedBall 0 (√q / 9) := by
    rw [mem_closedBall_zero_iff, norm_real, Real.norm_eq_abs, abs_of_nonneg hRadius]
  obtain ⟨w, hw, hw_eq⟩ := h_disc h_mem
  change star u ⬝ᵥ w = (↑(√q / 9) : ℂ) at hw_eq
  obtain ⟨z, hz, z', hz', h_eq⟩ := hc w hw
  have h_mul : ‖c‖ * (√q / 9) = ‖star (c • u) ⬝ᵥ w‖ := by
    rw [star_smul, smul_dotProduct, hw_eq, smul_eq_mul, norm_mul, norm_star, norm_real,
      Real.norm_eq_abs, abs_of_nonneg hRadius]
  have h_test : ‖c‖ * (√q / 9) ≤ 1 / 3 :=
    h_mul.trans_le ((congrArg norm h_eq).le.trans (complexLevel_closePairs_form_sub_le hF hz hz'))
  rw [mem_closedBall_zero_iff, le_div_iff₀ (sqrt_pos.2 hq)]
  linarith only [h_test]

private lemma complexLevel_orthonormalPart_gram (hF : RealPlaceSizes 𝔰 ρ s b) :
    hF.complexLevel.orthonormalPartᴴ * (𝔰.J₁ * hF.complexLevel.orthonormalPart) = 1 := by
  ext
  simp [complexBasis, Matrix.mul_apply, Matrix.one_apply, sum_sum_type, splitGram, middleGram,
    Subtype.val_inj]

private lemma J₁_mulVec_eq_self_of_restricted_sub {z : 𝔰.BesselIndex → ℂ}
    (hz : (1 - 𝔰.J₁).submatrix (Sum.map id (inl ∘ inr)) id *ᵥ z = 0) :
    𝔰.J₁ *ᵥ z = z := by
  simp [mulVec_eq_sum, funext_iff, splitGram, middleGram] at hz ⊢
  grind

set_option maxHeartbeats 1000000 in
/-- For L ≥ ρ, the gauge of the level at ℂ with sizes B_j = {x : |x| ≤ L^j} and constant Λ = L². -/
noncomputable def RealPlaceSizes.gauge (hF : RealPlaceSizes 𝔰 ρ s b) (hρ : ρ ≤ L := by rfl) :
  Gauge hF.complexLevel := by
  obtain ⟨hk, _, h4⟩ := hF.k_eq, hF.eight_mul_r_le_rho, hF.ten_le.trans hρ
  refine ⟨⟨fun j ↦ {x | ‖x‖ ≤ L ^ j}, ?_, fun c k ↦ by
    rify at c; simp_all [pow_succ']; grw [norm_sum_le, k]; simp; bound, ?_, ?_, by simp [
    inv_eq_left_inv IsHermInvolution.mul_self,
    (entry_norm_bound_of_unitary IsHermInvolution.mem_unitary ..).trans, h4.trans']⟩,
    .ofReal L ^ 2, fun _ ↦ by simpa [closedBall] using isCompact_closedBall (0 : ℂ) _, ?_, ?_, by
    simp [HasMatSize, apply_ite, complexBasis]
    grind [norm_add_le, norm_one, norm_I], by simp +contextual [HasMatSize, (norm_apply_le_l2_opNorm
    ..).trans, hρ.trans'], fun u h i ↦ by simp_all; grind [PiLp.norm_apply_le (toLp 2 u) i], ?_, by
    simp (disch := positivity) [← mem_closedBall_zero_iff, -mem_closedBall]
    grw [pi_le_four, h4]; ring_nf; bound, fun σ _ j _ h ↦ .trans_eq ?_ (mul_one _), ?_⟩
  iterate 6 simp (disch := positivity) [pow_add, ← ofReal_norm, pow_right_comm, abs_of_pos] <;>
    bound [two_le_pi, sq_nonneg (L - 1)]
  · grw [Measure.map_apply, prod_apply_symm, complexPlace_skewMeasure, lintegral_map_le,
      ← lintegral_cauchyPDF_eq_one 0 one_ne_zero, ← lintegral_const_mul]
    gcongr with r; grw [measure_mono (t := closedBall 0 (2 * L ^ j / ‖r + Complex.I‖) ×ˢ
      closedBall 0 (L ^ j)) fun p h ↦ ?_]
    · simp (disch := positivity) [norm_eq_sqrt_sq_add_sq, volume_eq_prod, cauchyPDF,
        cauchyPDFReal, field]
      exact flatChart_volume_factor_le h4 _ _ 𝔰.ϱ (by simpa using h)
    simp (disch := positivity) [Place.flatChart, neg_add_eq_sub, mul_assoc,
      inv_def (starRingEnd ℂ _), ← mul_sub] at h ⊢; nth_grw 1 [← abs_im_le_norm (_ - _),
      le_div_iff₀ (by simp [Complex.ext_iff]), norm_add_le] at *
    simp_all [entrywise, ← Finset.sum_add_distrib, mul_comm]; linarith
    all_goals measurability
  let N := (1 - 𝔰.J₁).submatrix (.map id (inl ∘ inr)) id
  set e := hF.complexLevel.orthonormalPart
  intro x _ y _ v W
  refine (exists_orthonormal_ker_lintegral_le (fromRows v (fromRows (N * x⁻¹.1.1 * e) (N * (x *
    y)⁻¹.1.1 * e))) (by simp [volumeExponent, hk]; lia) h4 (by grw [rank_le_card_height]; simp; lia)
    (by simp_all; bound)).elim fun _ ⟨O, z, o, I⟩ ↦ ⟨_, by fun_prop, fun u ↦ ?_, I⟩
  clear * - z o
  generalize hr : star _ ⬝ᵥ Oᴴ *ᵥ u = r
  by_cases hr_zero : r = 0; simp [hr_zero]
  have B : closedBall 0 (|√‖r‖| / 9) ⊆ (star u ⬝ᵥ ·) '' W := fun t h ↦ by
    let w := O *ᵥ (t / r) • Oᴴ *ᵥ u
    have he : eᴴ * (𝔰.J₁ * e) = 1 := complexLevel_orthonormalPart_gram hF
    have hNorm : ‖star w ⬝ᵥ w‖ ≤ (9 : ℝ)⁻¹ ^ 2 :=
      norm_dot_scaled_projection O o hr hr_zero (mem_closedBall_zero_iff.1 h)
    have k {g : 𝔰.G₁} (a : N * g.1.1 * e * O = 0) : ‖toLp 2 (g.1.1 *ᵥ e *ᵥ w)‖ ≤ 9⁻¹ := by
      have hFix : 𝔰.J₁ *ᵥ g.1.1 *ᵥ e *ᵥ w = g.1.1 *ᵥ e *ᵥ w := by
        apply J₁_mulVec_eq_self_of_restricted_sub
        change N *ᵥ g.1.1 *ᵥ e *ᵥ w = 0
        simp [w, ← Matrix.mul_assoc, a]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
        ((norm_sq_mulVec_of_fixed g e he w hFix).trans_le hNorm)
    use w, ⟨by simp [-mulVec_smul, w, show v * O = 0 from congr(toRows₁ $z)], (by simp; grind
      [norm_sub_le] : _ → _ → _) (k congr($z ∘ inr ∘ inl)) (k congr($z ∘ inr ∘ inr))⟩; simp_all [w]
  have hr_pos : 0 < ‖r‖ := norm_pos_iff.2 hr_zero
  exact complexLevel_projection_volume_bounds hF hr_pos
    (by simpa only [abs_of_nonneg (sqrt_nonneg _)] using B)

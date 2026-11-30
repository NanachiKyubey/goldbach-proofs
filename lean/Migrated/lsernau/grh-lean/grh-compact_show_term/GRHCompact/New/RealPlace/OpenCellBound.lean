import GRHCompact.New.Filling.StableCells
import GRHCompact.New.RealPlace.SobolevCell

/-! Part of: Real-place Bessel integrals: band limits, energy and open-cell bound (see
New.Filling.FillingData).

This file: Mean-square bound for Bessel integrals on the open cell. -/

open Finset Fintype Subgroup Matrix MeasureTheory Norms.L2Operator ProbabilityTheory
  ENNReal Metric IdemSemiring Measure ComplexConjugate Fin
attribute [-instance] toMulLeftMono toCanonicallyOrderedAdd

private lemma openCell_scale {𝔰 : Shape} {ρ : ℝ} {Z : 𝔰.FrameMat}
    (hρ : 1 ≤ ρ) (hn : (𝔰.n : ℝ) ≤ ρ) (hg : 0 < gramDiscReal Z)
    (hZ : ∀ a b, ‖Z a b‖ ≤ ρ ^ 2) :
    (ρ ^ (9 * 𝔰.n) / gramDiscReal Z)⁻¹ ≤ gramDiscReal Z ∧
      ρ ≤ ρ ^ (9 * 𝔰.n) / gramDiscReal Z := by
  have hρ₀ : 0 ≤ ρ := zero_le_one.trans hρ
  have hcard : (card (Fin 𝔰.n) : ℝ) ≤ ρ := by simpa only [Fintype.card_fin] using hn
  have hnorm : ‖Z‖ ≤ ρ ^ 4 := by
    calc
      _ ≤ (card (Fin 𝔰.n) : ℝ) * card (Fin 𝔰.n) * ρ ^ 2 := l2_opNorm_le_of_apply hZ
      _ ≤ ρ * ρ * ρ ^ 2 := by gcongr
      _ = _ := by ring
  have hdet : ‖Z.det‖ ≤ (ρ ^ 4) ^ 𝔰.n := by
    calc
      _ ≤ ‖Z‖ ^ card (Fin 𝔰.n) := norm_det_le_norm_pow
      _ ≤ _ := by simpa only [Fintype.card_fin] using
        pow_le_pow_left₀ (norm_nonneg Z) hnorm 𝔰.n
  have hdisc : gramDiscReal Z ≤ ((ρ ^ 4) ^ 𝔰.n) ^ 2 := by
    calc
      _ = ‖Z.det‖ ^ 2 * cornerDefect Z := gramDiscReal_eq (mem_openCell_iff.2 hg).1
      _ ≤ ‖Z.det‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (sq_nonneg _)
      _ = ‖Z.det‖ ^ 2 := mul_one _
      _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) hdet 2
  constructor
  · rw [inv_div]
    exact div_le_self hg.le (one_le_pow₀ hρ)
  · apply (le_div_iff₀ hg).2
    calc
      _ ≤ ρ * ((ρ ^ 4) ^ 𝔰.n) ^ 2 := mul_le_mul_of_nonneg_left hdisc hρ₀
      _ = ρ ^ (8 * 𝔰.n + 1) := by rw [← pow_mul, ← pow_mul, ← pow_succ']; congr 1; omega
      _ ≤ _ := pow_le_pow_right₀ hρ (by unfold Shape.n; omega)

private lemma norm_frameMatrix_le_of_bounded_mul {𝔰 : Shape} {s y : 𝔰.G₁} {C : ℝ}
    (hy : ‖y.1.1‖ ≤ C) (hsy : ‖(s * y).1.1‖ ≤ C) (a b : Fin 𝔰.n) :
    ‖frameMatrix s a b‖ ≤ C * C := by
  calc
    _ ≤ ‖s.1.1‖ := norm_apply_le_l2_opNorm _ _
    _ = ‖(s * y * y⁻¹).1.1‖ := by rw [mul_inv_cancel_right]
    _ = ‖(s * y).1.1 * (y⁻¹).1.1‖ := rfl
    _ ≤ _ := norm_mul_le_of_le hsy ((U.norm_inv _).trans_le hy)

private lemma norm_le_of_gramSection_mul {𝔰 : Shape} {M : ℝ} {Z : 𝔰.FrameMat} {z : 𝔰.G₁}
    (h1 : 1 ≤ M) (h8 : 8 * (𝔰.ϱ + 1) ≤ M) (hO : Z ∈ 𝔰.openCell)
    (hγ' : M⁻¹ ≤ gramDiscReal Z) (z' : ‖Z⁻¹‖ ≤ M ^ (9 * 𝔰.n))
    (h : z ∈ frameBox M) (hy : besselSize (gramSection Z * z) ≤ M) :
    ‖z.1.1‖ ≤ (M ^ (9 * 𝔰.n)) ^ 5 := by
  have q : M ≤ M ^ (9 * 𝔰.n) := le_self_pow₀ h1 (by unfold Shape.n; omega)
  have l (Z' : 𝔰.FrameMat) (a : M⁻¹ ≤ gramDiscReal Z') (b : ∀ i j, ‖Z' i j‖ ≤ M ^ 2) :=
    mem_openCell_and_bounds_of_near (𝔰 := 𝔰) (Z := Z') a h8 b le_rfl
      (mem_ball_self (inv_pos.mpr (pow_pos (pow_pos (zero_lt_one.trans_le h1) _) _)))
  change ∀ a : Fin 𝔰.n, ‖frameVector z a‖ ≤ M at h
  choose w hw f using exists_norm_le_of_besselSize_le hy
  obtain ⟨b, K, this⟩ := (norm_frameVector_le · |>.trans f), congr($(submatrix_mul_besselFrame hw
    (w * (gramSection Z * z))⁻¹.1.1 id) * $(realFrameGram_eq_frameMatrix_mul (gramSection Z)
    hw)ᴴ⁻¹), congr((gramSection Z * z)⁻¹ * $((coe_gramSection hO).trans (sectionMatrix.eq_1 ..)))
  choose _ _ N _ using l (realFrameGram (w * gramSection Z)) (by
    simpa [← Filling.frameDisc_frameGram_besselU_mul hw (one_mem _), realFrameGram_gramSection hO,
      gramDiscReal]) (by grw [norm_realFrameGram_le_mul, b, sq]; simp_intro ..; grw [h])
  grw [q] at h b h8; set Q := M ^ _
  grw [pow_succ', ← h8,
    ← norm_le_of_mem_frameBox _ (h · |>.trans (by bound))]; simp; bound
  intro
  simp [← sectionMatrix_mul_frameCols, ← Matrix.mul_assoc, Matrix.mul_sub, mul_add,
    ← coe_gramSection hO, realFrameGram_gramSection hO, ← mul_inclMatrix,
    det_eq_one_of_unitriangular (frameMatrix_unitriangular hw)] at this K ⊢; rw [this, K]
  simp [diagLast, eq_comm, Matrix.mul_apply, Matrix.one_apply, diagonal, inclMatrix,
    sum_univ_castSucc, sectionCoeff, ← Pi.add_def, ← sum_fn, ← Matrix.mul_inv_rev]
  grw [norm_add₃_le, norm_sum_le, norm_sum_le]
  norm_num [frameVector, PiLp.norm_eq_of_L2, mul_pow, ← sum_mul, forall_fin_succ',
    ← conjTranspose_nonsing_inv, ← mul_assoc, -sum_sum_type] at h b ⊢
  grw [b.1, b.2, h.1]
  repeat grw [norm_apply_le_l2_opNorm]
  grw [N, z']; simp [field]; nlinarith

set_option maxHeartbeats 1_000_000 in
/-- Open-cell bound. For ρ ≥ B, 𝗀(Z(γ)) > 0, Box(ρ) meeting γBox(ρ): there are compact A, random
t ∈ 𝖴⁰H and n of mass ≤ `cellMass` with 𝔼‖∫_A φ(y) W(γty)W(ty)* dy‖² ≤ ∫|φ|² dn; almost
surely A contains the y ∈ Box(ρ) with R(γty) ≤ ρ. -/
lemma BesselSystem.open_cell {𝔰 B f ρ γ y} (X : BesselSystem 𝔰 B f) (hγ : 0 < gramDiscReal
  (realFrameGram γ)) (hy : y ∈ frameBox ρ) (hz : γ⁻¹ * y ∈ frameBox ρ) (hρ : B ≤ ρ) : ∃ A n m, ∃ t :
  U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) × (𝔰.middleGram (1 : ℂ)).besselU0 → _, IsCompact A ∧ Measurable t ∧
  IsL2Contraction m (volume.restrict A) n (fun (i, j) x y ↦
  X.W .full (γ * t x * y) i * conj (X.W .full (t x * y) j)) ∧ IsProbabilityMeasure m ∧
  IsFiniteMeasure n ∧ n.real .univ ≤ cellMass γ X.deg ρ (card X.I) ∧ ∀ᵐ x ∂m, t x ∈ besselU0 ⊔
  besselH ∧ ∀ y ∈ frameBox ρ, besselSize (γ * t x * y) ≤ ρ → y ∈ A := by
  have hRank : 8 * 𝔰.r ≤ ρ := X.eight_mul_rank_le.trans hρ
  have hnr : (𝔰.n : ℝ) ≤ 𝔰.r := by
    exact_mod_cast (show 𝔰.n ≤ 𝔰.r by
      simp only [Shape.n, Shape.r, Shape.BesselIndex, Shape.MiddleIndex, SplitIndex,
        Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
      omega)
  have h8 : 8 * (𝔰.ϱ + 1) ≤ ρ :=
    (mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_add, Nat.cast_one] using hnr)
      (by norm_num)).trans hRank
  have hn : (𝔰.n : ℝ) ≤ ρ := by push_cast; linarith only [h8, show 0 ≤ (𝔰.ϱ : ℝ) by positivity]
  have one_le_n : 1 ≤ (𝔰.n : ℝ) := by exact_mod_cast (show 1 ≤ 𝔰.n by simp [Shape.n])
  have h1 : 1 ≤ ρ := one_le_n.trans hn
  have hDeg := X.deg_pos
  rw [cellMass]
  have hZ a c := (norm_realFrameGram_le_mul ..).trans (by grw [hy a, hz c, ← sq])
  set Z := realFrameGram γ
  set M : ℝ := ρ ^ (9 * 𝔰.n) / gramDiscReal Z
  obtain ⟨hγ', r⟩ := openCell_scale (𝔰 := 𝔰) h1 hn hγ hZ
  change M⁻¹ ≤ gramDiscReal Z at hγ'
  change ρ ≤ M at r
  clear_value M
  replace hZ a b := (hZ a b).trans (pow_le_pow_left₀ (zero_le_one.trans h1) r 2)
  replace h8 := h8.trans r
  replace h1 := h1.trans r
  have l (Z' : 𝔰.FrameMat) (a : M⁻¹ ≤ gramDiscReal Z') (b : ∀ i j, ‖Z' i j‖ ≤ M ^ 2) :=
    mem_openCell_and_bounds_of_near (𝔰 := 𝔰) (Z := Z') a h8 b le_rfl
      (mem_ball_self (inv_pos.mpr (pow_pos (pow_pos (zero_lt_one.trans_le h1) _) _)))
  obtain ⟨q, -, hO, z', -⟩ := le_self_pow₀ h1 (n := 9 * 𝔰.n) nofun, l _ hγ' hZ
  obtain ⟨s, u, k, v, j, e⟩ := le_self_pow₀ (h1.trans q) (n := 5) nofun,
    exists_eq_mul_gramSection_mul hO rfl
  have hT : 8 * 𝔰.r ≤ (M ^ (9 * 𝔰.n)) ^ 5 :=
    ((hRank.trans r).trans q).trans s
  obtain ⟨A, Ω, hA, hΩ, h0, hv, hs, hβ3, hβ1⟩ := exists_tube (𝔰 := 𝔰) hT
  obtain ⟨n, c, w, o, t, R⟩ := besselU0_sup_besselH_le_besselS
    (mul_mem_sup (unipotentOf_mem_besselU0 u) (toBesselH_mem k)), 𝔰.openCellConst_pos, toReal_pos h0
    hv, hA.measurableSet, le_self_pow₀ (s.trans' (by bound)) 𝔰.ϱ.succ_ne_zero,
    X.tail.isBesselFunction .full
  let radius := ((((M ^ (9 * 𝔰.n)) ^ 5) ^ 𝔰.n) ^ 20)
  let w₀ (g : 𝔰.G₁) : ℝ≥0∞ := ‖X.W .full g‖ₑ ^ 2
  have hw₀ : Measurable w₀ := R.stronglyMeasurable.eNorm.pow_const 2
  have hφm : Measurable (A.indicator (1 : 𝔰.G₁ → ℝ≥0∞)) := measurable_const.indicator o
  have w₀Inv : besselS.FixesLeft w₀ :=
    fun s hs g ↦ congrArg (· ^ 2) (R.enorm_besselS_mul hs g)
  have hRadius : 1 ≤ radius := one_le_pow₀ (one_le_pow₀ ((h1.trans q).trans s))
  have hFrame (g : 𝔰.G₁) (hg : A.indicator (1 : 𝔰.G₁ → ℝ≥0∞) g ≠ 0)
      (u : 𝔰.G₁) (_ : u ∈ besselU) (hug : A.indicator (1 : 𝔰.G₁ → ℝ≥0∞) (u * g) ≠ 0)
      (a b : Fin 𝔰.n) : ‖frameMatrix u a b‖ ≤ radius * radius :=
    norm_frameMatrix_le_of_bounded_mul (hs _ (Set.mem_of_indicator_ne_zero hg))
      (hs _ (Set.mem_of_indicator_ne_zero hug)) a b
  have V := @lintegral_mul_le_of_frameMatrix_le 𝔰 w₀ (A.indicator 1) _ (radius * radius) hw₀ hφm
    w₀Inv hβ1 hFrame (one_le_mul_of_one_le_of_one_le hRadius hRadius)
  dsimp only [w₀, radius] at V
  grw [X.tail.lintegral_sq_full_eq, (by bound : 2 ≤ M)] at V
  have T (x : _ × besselU0) := mul_mem
    (mul_mem_sup (unipotentOf_mem_besselU0 v) (toBesselH_mem (j * x.1⁻¹))) (mem_sup_left x.2⁻¹.2)
  refine' ⟨A, _, _, _, hA, by fun_prop, fun φ C mφ hC ↦ _, cond_isProbabilityMeasure_of_finite
    .., @smul_finite _ _ _ (isFiniteMeasure_withDensity (V.trans_lt (by finiteness)).ne) .., _,
    ae_cond_of_forall_mem (.prod .univ hΩ) fun x hx ↦ ⟨T x,
    (mul_left_surjective (x.2 * embedH x.1)).forall.2 fun z ↦ _⟩⟩
  · have i := (volume.integrableOn_of_bounded hA.measure_ne_top
      (by fun_prop) (.of_forall hC)).integrable_indicator o
    have b j := by simpa [Pi.mul_def] using i.mul_of_top_left (R.memLp_top.eval_piLp j).star
    have S {β} hi b := funext (eval_integral_piLp (R.integrable_smul (x := β) hi b).eval_piLp)
      ▸ euclidean_enorm_sq_eq_sum _
    have c g j := S ((starL' ℝ).integrable_comp_iff.2 ((R.integrable_smul i g).eval_piLp j))
    have E x g j :=
      (R.enorm_integral_besselS_mul (besselU0_sup_besselH_le_besselS (T x)) .. ▸ c ..) ▸ c g j 1
    simp_rw [← RCLike.eNorm_conj (∫ _, _), ← integral_conj] at E
    simp [sum_prod_type, ← mul_assoc, ← integral_indicator o,
      Set.indicator_mul_left, -Subtype.forall] at E ⊢
    have hB₀ : 0 ≤ B := (by positivity : 0 ≤ 8 * (𝔰.r : ℝ)).trans X.eight_mul_rank_le
    have hBpow : B ^ 5 ≤ (M ^ (9 * 𝔰.n)) ^ 5 :=
      pow_le_pow_left₀ hB₀ ((hρ.trans r).trans q) 5
    have hSupport :
        Set.univ ×ˢ Ω ⊆ {ω : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) × (besselU0 : Subgroup 𝔰.G₁) |
          ‖ω.2.1.1.1‖ ≤ (((M ^ (9 * 𝔰.n)) ^ 5) ^ 𝔰.n) ^ 20} := by
      intro ω hω
      have hOne : ‖(1 : 𝔰.G₁).1.1‖ ≤ (M ^ (9 * 𝔰.n)) ^ 5 := by
        simpa using (h1.trans q).trans s
      have hTube := hβ3 ω.2 hω.2 1 hOne
      exact hs _ (by simpa only [mul_one] using hTube)
    grw [(E ..).le, lintegral_congr fun x ↦ sum_comm.trans (sum_congr rfl fun j _ ↦ .trans (by
      simp [e, mul_assoc]; ac_rfl) (R.enorm_integral_besselS_mul n _ (gramSection Z *
      (x.2 * embedH x.1)⁻¹) ▸ S (b j) _).symm), ProbabilityTheory.cond, lintegral_smul_measure,
      lintegral_finsetSum, fun j ↦ (lintegral_gramSection_integral_le (hT.trans t) (X.hasSchurBound _
      (hBpow.trans t)) (half_pos hγ) (mem_openCell_and_bounds_of_near hγ' h8 hZ (s.trans t))
      (by fun_prop) (b j) (by simp +contextual [hs])).trans'
      (lintegral_mono_set hSupport), ← mul_sum,
      ← lintegral_finsetSum', lintegral_withDensity_eq_lintegral_mul, ← smul_mul_assoc]; gcongr 1
    simp [Set.indicator, apply_ite, mul_comm, mul_pow, euclidean_enorm_sq_eq_sum,
      mul_sum]; repeat fun_prop
  iterate 4 simp [*, mul_eq_top, real_def, not_le_of_gt, half_pos hγ]
  grw [V]; simp (disch := positivity) [field]; ring_nf; gcongr <;> simp; finiteness
  simp [e, frameBox, mul_assoc, frameVector_mul, mem_sup_left, mem_sup_right]
  -- two frames: a point with bounded frame whose image under `gramSection Z` has bounded size is
  -- bounded
  grw [r, ← mul_assoc, besselSize_besselS_mul n]
  intro h hy
  apply hβ3 _ hx.2
  rw [norm_embedH_mul]
  exact norm_le_of_gramSection_mul h1 h8 hO hγ' z' h hy

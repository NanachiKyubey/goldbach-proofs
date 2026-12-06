import Goldbach.DoubleSieve5PoissonAux

/-! Uniform derivative bounds and rectangular truncation for the Poisson sum. -/

namespace Goldbach.DoubleSieve5Poisson

open MeasureTheory Set Finset Function
open scoped ContDiff FourierTransform SchwartzMap ENNReal

noncomputable section

private def supportBox : Set (ℝ × ℝ) := Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3

private theorem supportBox_compact : IsCompact supportBox := isCompact_Icc.prod isCompact_Icc

/-- A scaled weight on a fixed rectangle has a Fourier bound controlled by its derivative budget. -/
theorem ft2_derivative_bound {W : ℝ → ℝ → ℂ} (hW : ContDiff ℝ ∞ (uncurry W))
    (hcut : ∀ p : ℝ × ℝ, p ∉ Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3 → W p.1 p.2 = 0)
    (B : ℕ → ℝ) (N : ℕ) (hB : ∀ i ≤ N, ∀ p, ‖iteratedFDeriv ℝ i (uncurry W) p‖ ≤ B i)
    (s t : ℝ) :
    (max |s| |t|) ^ N * ‖DS5Plan.ft2 W s t‖ ≤
      36 * 2 ^ N * ∑ i ∈ Finset.range (N + 1), B i := by
  let E := WithLp 2 (ℝ × ℝ)
  let L : E ≃L[ℝ] ℝ × ℝ := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ
  have hs : HasCompactSupport (uncurry W) := HasCompactSupport.intro supportBox_compact hcut
  let f : 𝓢(E, ℂ) := (hs.comp_homeomorph L.toHomeomorph).toSchwartzMap (hW.comp L.contDiff)
  have hf : (f : E → ℂ) = uncurry W ∘ L.toContinuousLinearMap := rfl
  have hL (v : E) : ‖L v‖ ≤ ‖v‖ := by
    change ‖v.ofLp‖ ≤ ‖v‖
    rw [Prod.norm_def]
    exact max_le (WithLp.norm_fst_le ℝ (p := 2) v) (WithLp.norm_snd_le ℝ (p := 2) v)
  have hLn : ‖L.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact hL v
  let S := L ⁻¹' supportBox
  have hS : IsCompact S := L.toHomeomorph.isCompact_preimage.mpr supportBox_compact
  have hv : (volume : Measure E) S = (ENNReal.ofReal 6) ^ 2 := by
    change (volume : Measure E) (WithLp.ofLp ⁻¹' supportBox) = _
    rw [(WithLp.volume_preserving_ofLp ℝ ℝ).measure_preimage supportBox_compact.measurableSet.nullMeasurableSet]
    change ((volume : Measure ℝ).prod (volume : Measure ℝ))
      (Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3) = _
    rw [Measure.prod_prod, Real.volume_Icc]
    norm_num [pow_two]
  have hSf : tsupport (f : E → ℂ) ⊆ S := by
    apply closure_minimal _ hS.isClosed
    intro v hv
    by_contra! h
    exact hv (hcut (L v) h)
  have hder (i : ℕ) (hi : i ≤ N) (v : E) : ‖iteratedFDeriv ℝ i f v‖ ≤ B i := by
    rw [hf, L.toContinuousLinearMap.iteratedFDeriv_comp_right hW v
      (by exact_mod_cast (show (i : ℕ∞) ≤ ⊤ from le_top))]
    apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hLn)).trans (hB i hi (L v))
  have hIntegral (i : ℕ) (hi : i ≤ N) : (∫ v : E, ‖iteratedFDeriv ℝ i f v‖) ≤ 36 * B i := by
    have hfin : IsFiniteMeasure ((volume : Measure E).restrict S) :=
      isFiniteMeasure_restrict.mpr hS.measure_lt_top.ne
    have hin : Integrable (fun v : E => ‖iteratedFDeriv ℝ i f v‖) := by
      simpa only [pow_zero, one_mul] using SchwartzMap.integrable_pow_mul_iteratedFDeriv volume f 0 i
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) (fun v hv => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hv (hSf (tsupport_iteratedFDeriv_subset i h))),
        norm_zero])]
    calc
      _ ≤ ∫ _ : E in S, B i := integral_mono hin.integrableOn (integrable_const _) (hder i hi)
      _ = _ := by rw [setIntegral_const, measureReal_def, hv, ENNReal.toReal_pow,
          ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]; norm_num
  let p : E := WithLp.toLp 2 (s, t)
  have hp : 𝓕 (f : E → ℂ) p = DS5Plan.ft2 W s t := (ft2_eq_fourier hW.continuous hs s t).symm
  have hF := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := ⊤) (N := ⊤)
    (f.smooth ⊤) (fun i j _ _ => SchwartzMap.integrable_pow_mul_iteratedFDeriv volume f i j)
    (k := 0) (n := N) le_top le_top p
  simp only [norm_iteratedFDeriv_zero, hp, pow_zero, one_mul, zero_add, Finset.range_one,
    Finset.singleton_product, sum_map, Embedding.coeFn_mk] at hF
  have hn : max |s| |t| ≤ ‖p‖ := max_le
    (WithLp.norm_fst_le ℝ (p := 2) p) (WithLp.norm_snd_le ℝ (p := 2) p)
  calc
    _ ≤ ‖p‖ ^ N * ‖DS5Plan.ft2 W s t‖ := by gcongr
    _ ≤ (2 : ℝ) ^ N * ∑ i ∈ Finset.range (N + 1), ∫ v : E, ‖iteratedFDeriv ℝ i f v‖ := by
      simpa using hF
    _ ≤ (2 : ℝ) ^ N * ∑ i ∈ Finset.range (N + 1), 36 * B i := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i hi =>
        hIntegral i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))))
        (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
    _ = _ := by rw [← mul_sum]; ring

/-- The Fourier tail beyond either scaled axis cutoff, uniformly in the weight's derivative bounds.
The multipliers `phase` can be any bounded complex coefficients. -/
theorem ft2_rectangular_truncation {W : ℝ → ℝ → ℂ} (hW : ContDiff ℝ ∞ (uncurry W))
    (hcut : ∀ p : ℝ × ℝ, p ∉ Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3 → W p.1 p.2 = 0)
    (B : ℕ → ℝ) (N : ℕ) (hB : ∀ i ≤ N + 4, ∀ p, ‖iteratedFDeriv ℝ i (uncurry W) p‖ ≤ B i)
    (a b T : ℝ) (ha : 0 < a) (hb : 0 < b) (hT : 1 ≤ T)
    (S : Finset (ℤ × ℤ)) (hS : ∀ p ∉ S, T ≤ max (|(p.1 : ℝ)| * a) (|(p.2 : ℝ)| * b))
    (phase : ℤ × ℤ → ℂ) (hphase : ∀ p, ‖phase p‖ ≤ 1) :
    let f : ℤ × ℤ → ℂ := fun p => DS5Plan.ft2 W (p.1 * a) (p.2 * b) * phase p
    ‖(∑' p, f p) - ∑ p ∈ S, f p‖ ≤
      ((576 * 2 ^ (N + 4) * ∑ i ∈ Finset.range (N + 5), B i) /
        (T ^ N * (min 1 a) ^ 2 * (min 1 b) ^ 2)) *
          (∑' j : ℤ, ((1 + |(j : ℝ)|) ^ 2)⁻¹) ^ 2 := by
  let f : ℤ × ℤ → ℂ := fun p => DS5Plan.ft2 W (p.1 * a) (p.2 * b) * phase p
  let w (j : ℤ) := ((1 + |(j : ℝ)|) ^ 2)⁻¹
  let v (p : ℤ × ℤ) := w p.1 * w p.2
  let a₀ := min 1 a
  let b₀ := min 1 b
  let C := 36 * 2 ^ (N + 4) * ∑ i ∈ Finset.range (N + 5), B i
  let K := (16 * C) / (T ^ N * a₀ ^ 2 * b₀ ^ 2)
  have ha₀ : 0 < a₀ := lt_min zero_lt_one ha
  have hb₀ : 0 < b₀ := lt_min zero_lt_one hb
  have hTp : 0 < T := zero_lt_one.trans_le hT
  have hC : 0 ≤ C := by
    have hBn (i : ℕ) (hi : i ∈ Finset.range (N + 5)) : 0 ≤ B i :=
      (norm_nonneg _).trans (hB i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) (0, 0))
    dsimp [C]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg hBn)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hv (p : ℤ × ℤ) : 0 ≤ v p := by dsimp [v, w]; positivity
  have hmain (p : ℤ × ℤ) (hp : p ∉ S) : ‖f p‖ ≤ K * v p := by
    let U := max (|(p.1 : ℝ)| * a) (|(p.2 : ℝ)| * b)
    have hTU : T ≤ U := hS p hp
    have hU : 1 ≤ U := hT.trans hTU
    have hA' : a₀ * (1 + |(p.1 : ℝ)|) ≤ 2 * U := calc
      _ ≤ 1 + |(p.1 : ℝ)| * a := by
        rw [mul_add, mul_one, mul_comm a₀]
        exact add_le_add (min_le_left _ _) (mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _))
      _ ≤ 2 * U := by linarith [le_max_left (|(p.1 : ℝ)| * a) (|(p.2 : ℝ)| * b)]
    have hB' : b₀ * (1 + |(p.2 : ℝ)|) ≤ 2 * U := calc
      _ ≤ 1 + |(p.2 : ℝ)| * b := by
        rw [mul_add, mul_one, mul_comm b₀]
        exact add_le_add (min_le_left _ _) (mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _))
      _ ≤ 2 * U := by linarith [le_max_right (|(p.1 : ℝ)| * a) (|(p.2 : ℝ)| * b)]
    have hΦ : U ^ (N + 4) * ‖f p‖ ≤ C := by
      have hΦ' := ft2_derivative_bound hW hcut B (N + 4) hB ((p.1 : ℝ) * a) ((p.2 : ℝ) * b)
      simp only [abs_mul, abs_of_pos ha, abs_of_pos hb] at hΦ'
      apply le_trans _ hΦ'
      dsimp [f, U]
      rw [norm_mul]
      calc
        _ ≤ (max (|(p.1 : ℝ)| * a) (|(p.2 : ℝ)| * b)) ^ (N + 4) *
            (‖DS5Plan.ft2 W (p.1 * a) (p.2 * b)‖ * 1) := by gcongr; exact hphase p
        _ = _ := by rw [mul_one]
    have hout : (T ^ N * (a₀ * (1 + |(p.1 : ℝ)|)) ^ 2 * (b₀ * (1 + |(p.2 : ℝ)|)) ^ 2) *
        ‖f p‖ ≤ 16 * C := calc
      _ ≤ (U ^ N * (2 * U) ^ 2 * (2 * U) ^ 2) * ‖f p‖ := by gcongr
      _ = 16 * (U ^ (N + 4) * ‖f p‖) := by rw [pow_add]; ring
      _ ≤ _ := by gcongr
    have hpos : 0 < T ^ N * (a₀ * (1 + |(p.1 : ℝ)|)) ^ 2 * (b₀ * (1 + |(p.2 : ℝ)|)) ^ 2 := by positivity
    calc
      _ ≤ (16 * C) / (T ^ N * (a₀ * (1 + |(p.1 : ℝ)|)) ^ 2 * (b₀ * (1 + |(p.2 : ℝ)|)) ^ 2) :=
        (le_div_iff₀ hpos).mpr (by simpa only [mul_comm ‖f p‖] using hout)
      _ = _ := by simp only [K, v, w, mul_pow, mul_inv, div_eq_mul_inv]; ring
  have hsi : HasCompactSupport (uncurry W) := HasCompactSupport.intro supportBox_compact hcut
  have hsum : Summable (fun p => ‖f p‖) := by
    refine (summable_scaled_ft2 hW hsi ha hb).of_nonneg_of_le (fun _ => norm_nonneg _) fun p => ?_
    simp only [f, norm_mul]
    simpa using mul_le_mul_of_nonneg_left (hphase p) (norm_nonneg (DS5Plan.ft2 W (p.1 * a) (p.2 * b)))
  have hw : Summable w := summable_int_weight
  have hvsum : Summable v := hw.mul_of_nonneg hw (fun _ => by positivity) (fun _ => by positivity)
  have hvs : ∑' p, v p = (∑' j, w j) ^ 2 := by
    rw [hvsum.tsum_prod]
    simp only [v, tsum_mul_left, tsum_mul_right, pow_two]
  change ‖(∑' p, f p) - ∑ p ∈ S, f p‖ ≤ _
  rw [← hsum.of_norm.sum_add_tsum_subtype_compl S, add_sub_cancel_left]
  let S' : Set (ℤ × ℤ) := (↑S : Set (ℤ × ℤ))ᶜ
  calc
    _ ≤ ∑' p : S', ‖f p‖ := norm_tsum_le_tsum_norm (hsum.subtype _)
    _ ≤ ∑' p, K * v p := by
      rw [_root_.tsum_subtype S' (fun p : ℤ × ℤ => ‖f p‖)]
      apply (hsum.indicator _).tsum_le_tsum _ (hvsum.mul_left K)
      intro p
      by_cases hp : p ∈ S
      · rw [Set.indicator_of_notMem (show p ∉ S' from fun h => h hp)]
        exact mul_nonneg hK (hv p)
      · rw [Set.indicator_of_mem (show p ∈ S' from hp)]
        exact hmain p hp
    _ = K * (∑' j, w j) ^ 2 := by rw [tsum_mul_left, hvs]
    _ = _ := by dsimp [K, C, a₀, b₀, w]; ring

end

end Goldbach.DoubleSieve5Poisson

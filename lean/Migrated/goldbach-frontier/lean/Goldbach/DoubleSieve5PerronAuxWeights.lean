import Goldbach.DoubleSieve5PerronAuxKernel

/-! Abel summation for sharp real endpoints, including both smooth weights
and the continuous centering term. -/

open Complex DirichletCharacter Finset MeasureTheory Set

namespace Goldbach.DS5Perron

noncomputable def smooth (useLog : Bool) (u : ℝ) : ℂ :=
  if useLog then (Real.log u : ℂ) else 1

private noncomputable def smoothSlope (useLog : Bool) (u : ℝ) : ℂ :=
  if useLog then ((1 / u : ℝ) : ℂ) else 0

private theorem hasDerivAt_smooth (useLog : Bool) {d u : ℝ} (hd : 0 < d) (hu : 0 < u) :
    HasDerivAt (fun y : ℝ => smooth useLog (d * y)) (smoothSlope useLog u) u := by
  cases useLog
  · simpa [smooth, smoothSlope] using (hasDerivAt_const u (1 : ℂ))
  · have harg : HasDerivAt (fun y : ℝ => d * y) d u := by
      simpa using (hasDerivAt_id u).const_mul d
    have hlog := ((Real.hasDerivAt_log (mul_pos hd hu).ne').comp u harg).ofReal_comp
    have he : (d * u)⁻¹ * d = 1 / u := by field_simp [hd.ne', hu.ne']
    simpa only [smooth, smoothSlope, if_true, Bool.true_eq, he, Function.comp_def] using! hlog

private theorem hasDerivAt_densityPrimitive {t u : ℝ} (hu : 0 < u) :
    HasDerivAt (densityPrimitive t) (powerTwist t u) u := by
  let a : ℂ := 1 + (t : ℂ) * I
  have ha : a ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp [a] at this
  have h := (hasDerivAt_ofReal_cpow_const hu.ne' ha).div_const a
  have he : a - 1 = (t : ℂ) * I := by dsimp [a]; ring
  simpa only [densityPrimitive, powerTwist, he, mul_div_cancel_left₀ _ ha, a] using! h

theorem interval_finset_eq {l h : ℝ} (hl : 0 ≤ l) :
    (Finset.Icc 1 ⌊h⌋₊).filter (fun n : ℕ => l < (n : ℝ)) =
      Finset.Ioc ⌊l⌋₊ ⌊h⌋₊ := by
  ext n
  rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, ← Nat.floor_lt hl]
  omega

private theorem norm_smooth_bound (useLog : Bool) {M d u : ℝ}
    (hM : 1 ≤ M) (hd : 1 ≤ d) (hdM : d ≤ M) (hu : 1 / 2 ≤ u) (huM : u ≤ M) :
    ‖smooth useLog (d * u)‖ ≤ 1 + 2 * Real.log M := by
  have hpos : 0 < d * u := by positivity
  have hmin : 1 / 2 ≤ d * u := by nlinarith
  have hmax : d * u ≤ M * M := by gcongr
  have hLogM := Real.log_nonneg hM
  cases useLog
  · simp [smooth]
    linarith
  · rw [show smooth true (d * u) = (Real.log (d * u) : ℂ) by rfl, norm_real, Real.norm_eq_abs, abs_le]
    have hlo := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hmin
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub] at hlo
    have hhi := Real.log_le_log hpos hmax
    have hM0 : M ≠ 0 := by linarith
    rw [Real.log_mul hM0 hM0] at hhi
    exact ⟨by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)], by linarith⟩

/-- A uniform discrepancy for the unweighted prefixes gives the discrepancy
for either smooth coefficient on all subintervals of a dyad. -/
theorem weighted_interval_of_prefix {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (useLog : Bool) {t D d l h M K : ℝ} {γ : ℂ}
    (hM : 1 ≤ M) (hd : 1 ≤ d) (hdM : d ≤ M) (hD : 1 / 2 ≤ D)
    (hDl : D ≤ l) (hlh : l ≤ h) (hhD : h ≤ 2 * D) (hhM : h ≤ M) (hK : 0 ≤ K)
    (hpref : ∀ u ∈ Set.Icc l h, ‖prefixSum χ t u - γ * densityPrimitive t u‖ ≤ K) :
    ‖(∑ n ∈ Finset.Ioc ⌊l⌋₊ ⌊h⌋₊,
        smooth useLog (d * n) * χ (n : ZMod q) * powerTwist t n) -
      γ * (∫ u in l..h, smooth useLog (d * u) * powerTwist t u)‖ ≤
      (3 + 4 * Real.log M) * K := by
  let f (u : ℝ) := smooth useLog (d * u)
  let f' (u : ℝ) := smoothSlope useLog u
  let G (u : ℝ) := γ * densityPrimitive t u
  let a (n : ℕ) := if n = 0 then 0 else χ (n : ZMod q) * powerTwist t n
  have hD0 : 0 < D := by linarith
  have hl0 : 0 ≤ l := by linarith
  have hpos (u : ℝ) (hu : u ∈ Set.Icc l h) : 0 < u := hD0.trans_le (hDl.trans hu.1)
  have hf (u : ℝ) (hu : u ∈ Set.Icc l h) : HasDerivAt f (f' u) u :=
    hasDerivAt_smooth useLog (by linarith) (hpos u hu)
  have hG (u : ℝ) (hu : u ∈ Set.Icc l h) : HasDerivAt G (γ * powerTwist t u) u :=
    (hasDerivAt_densityPrimitive (hpos u hu)).const_mul γ
  have hfc : ContinuousOn f (Set.Icc l h) := fun u hu => (hf u hu).continuousAt.continuousWithinAt
  have hGc : ContinuousOn G (Set.Icc l h) := fun u hu => (hG u hu).continuousAt.continuousWithinAt
  have hf'c : ContinuousOn f' (Set.Icc l h) := by
    intro u hu
    have huc : ContinuousAt (fun v : ℝ => (1 / v : ℝ)) u :=
      continuousAt_const.div continuousAt_id (hpos u hu).ne'
    cases useLog
    · exact continuousWithinAt_const
    · exact (continuous_ofReal.continuousAt.comp huc).continuousWithinAt
  have hγc : ContinuousOn (fun u : ℝ => γ * powerTwist t u) (Set.Icc l h) := by
    intro u hu
    have hpow : ContinuousAt (powerTwist t) u := by
      by_cases ht : (t : ℂ) * I = 0
      · have heq : powerTwist t = fun _ => 1 := funext fun v => by simp [powerTwist, ht]
        rw [heq]
        exact continuousAt_const
      · exact (hasDerivAt_ofReal_cpow_const (hpos u hu).ne' ht).continuousAt
    exact (continuousAt_const.mul hpow).continuousWithinAt
  have hf'I : IntervalIntegrable f' volume l h := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hlh]
    exact hf'c.integrableOn_Icc
  have hγI : IntervalIntegrable (fun u : ℝ => γ * powerTwist t u) volume l h := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hlh]
    exact hγc.integrableOn_Icc
  have hsum0 (u : ℝ) : (∑ n ∈ Finset.Icc 0 ⌊u⌋₊, a n) = prefixSum χ t u := by
    have he : Finset.Icc 0 ⌊u⌋₊ = insert 0 (Finset.Icc 1 ⌊u⌋₊) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [he, Finset.sum_insert (by simp), show a 0 = 0 by simp [a], zero_add, prefixSum]
    refine Finset.sum_congr rfl fun n hn => ?_
    exact if_neg (Nat.ne_of_gt (Finset.mem_Icc.mp hn).1)
  have hDisc :
      (∑ n ∈ Finset.Ioc ⌊l⌋₊ ⌊h⌋₊, f n * χ (n : ZMod q) * powerTwist t n) =
        f h * prefixSum χ t h - f l * prefixSum χ t l -
          ∫ u in l..h, f' u * prefixSum χ t u := by
    have hf'd : Set.EqOn (deriv f) f' (Set.Icc l h) := fun u hu => (hf u hu).deriv
    have hf'int : IntegrableOn (deriv f) (Set.Icc l h) :=
      hf'c.integrableOn_Icc.congr_fun (fun u hu => (hf'd hu).symm) measurableSet_Icc
    have hAbel := sum_mul_eq_sub_sub_integral_mul (f := f) a hl0 hlh
      (fun u hu => (hf u hu).differentiableAt) hf'int
    simp_rw [hsum0, ← intervalIntegral.integral_of_le hlh] at hAbel
    calc
      _ = ∑ n ∈ Finset.Ioc ⌊l⌋₊ ⌊h⌋₊, f n * a n := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have han : a n = χ (n : ZMod q) * powerTwist t n :=
          if_neg (by have := (Finset.mem_Ioc.mp hn).1; omega)
        rw [han]
        ring
      _ = _ := by
        rw [hAbel]
        congr 1
        apply intervalIntegral.integral_congr
        intro u hu
        rw [Set.uIcc_of_le hlh] at hu
        dsimp only
        rw [hf'd hu]
  have hCont : γ * (∫ u in l..h, f u * powerTwist t u) =
      f h * G h - f l * G l - ∫ u in l..h, f' u * G u := by
    have hParts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
      (u := f) (v := G) (u' := f') (v' := fun u => γ * powerTwist t u)
      (fun u hu => (hf u (by simpa only [Set.uIcc_of_le hlh] using hu)).hasDerivWithinAt)
      (fun u hu => (hG u (by simpa only [Set.uIcc_of_le hlh] using hu)).hasDerivWithinAt)
      hf'I hγI
    rw [← hParts, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only
    ring
  have hDiff :
      (∫ u in l..h, f' u * (prefixSum χ t u - G u)) =
        (∫ u in l..h, f' u * prefixSum χ t u) - (∫ u in l..h, f' u * G u) := by
    have hIP : IntervalIntegrable (fun u => f' u * prefixSum χ t u) volume l h := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hlh]
      simp_rw [← hsum0]
      exact integrableOn_mul_sum_Icc a hl0 hf'c.integrableOn_Icc
    have hIG : IntervalIntegrable (fun u => f' u * G u) volume l h := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hlh]
      exact (hf'c.mul hGc).integrableOn_Icc
    simp_rw [mul_sub]
    exact intervalIntegral.integral_sub hIP hIG
  have hEnds (u : ℝ) (hu : u ∈ Set.Icc l h) :
      ‖f u * (prefixSum χ t u - G u)‖ ≤ (1 + 2 * Real.log M) * K := by
    rw [_root_.norm_mul]
    exact mul_le_mul (norm_smooth_bound useLog hM hd hdM (hD.trans (hDl.trans hu.1)) (hu.2.trans hhM))
      (hpref u hu) (norm_nonneg _) (by linarith [Real.log_nonneg hM])
  have hIntegral : ‖∫ u in l..h, f' u * (prefixSum χ t u - G u)‖ ≤ K := by
    have hInt : ‖∫ u in l..h, f' u * (prefixSum χ t u - G u)‖ ≤ (K / D) * |h - l| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro u hu
      rw [Set.uIoc_of_le hlh] at hu
      have hu' : u ∈ Set.Icc l h := ⟨hu.1.le, hu.2⟩
      have he : ‖f' u‖ ≤ 1 / D := by
        cases useLog
        · simpa [f', smoothSlope] using (show 0 ≤ 1 / D by positivity)
        · change ‖((1 / u : ℝ) : ℂ)‖ ≤ 1 / D
          rw [Complex.norm_of_nonneg (one_div_nonneg.mpr (hpos u hu').le)]
          exact one_div_le_one_div_of_le hD0 (hDl.trans hu'.1)
      rw [_root_.norm_mul]
      exact (mul_le_mul he (hpref u hu') (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hlen : |h - l| ≤ D := by rw [abs_of_nonneg (sub_nonneg.mpr hlh)]; linarith
    calc
      _ ≤ (K / D) * |h - l| := hInt
      _ ≤ (K / D) * D := mul_le_mul_of_nonneg_left hlen (by positivity)
      _ = K := div_mul_cancel₀ _ hD0.ne'
  change ‖(∑ n ∈ Finset.Ioc ⌊l⌋₊ ⌊h⌋₊, f n * χ (n : ZMod q) * powerTwist t n) -
    γ * (∫ u in l..h, f u * powerTwist t u)‖ ≤ _
  have heq :
      (∑ n ∈ Finset.Ioc ⌊l⌋₊ ⌊h⌋₊, f n * χ (n : ZMod q) * powerTwist t n) -
        γ * (∫ u in l..h, f u * powerTwist t u) =
      f h * (prefixSum χ t h - G h) - f l * (prefixSum χ t l - G l) -
        ∫ u in l..h, f' u * (prefixSum χ t u - G u) := by
    rw [hDisc, hCont, hDiff]
    ring
  rw [heq]
  calc
    _ ≤ ‖f h * (prefixSum χ t h - G h)‖ + ‖f l * (prefixSum χ t l - G l)‖ +
        ‖∫ u in l..h, f' u * (prefixSum χ t u - G u)‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (1 + 2 * Real.log M) * K + (1 + 2 * Real.log M) * K + K :=
      add_le_add (add_le_add (hEnds h ⟨hlh, le_rfl⟩) (hEnds l ⟨le_rfl, hlh⟩)) hIntegral
    _ = _ := by ring

end Goldbach.DS5Perron

import Goldbach.DoubleSieve5LocalFourierAuxPrincipal
import Goldbach.DoubleSieve5LocalFourierAuxPush

/-! Finite measure representations of the subtracted smooth sides and their principal product. -/

namespace Goldbach.DoubleSieve5LocalFourier

open Finset Set MeasureTheory
open scoped Classical

noncomputable section

private theorem smooth_measurable (useLog : Bool) : Measurable (DS5Plan.smooth useLog) := by
  cases useLog
  · exact measurable_const
  · exact Complex.continuous_ofReal.measurable.comp Real.measurable_log

private theorem smooth_integrable {D : ℝ} (hD : 0 < D) (useLog : Bool) :
    IntegrableOn (DS5Plan.smooth useLog) (Icc D (2 * D)) := by
  apply ContinuousOn.integrableOn_compact isCompact_Icc
  cases useLog
  · exact continuousOn_const
  · apply Complex.continuous_ofReal.comp_continuousOn
    exact Real.continuousOn_log.mono fun y hy => ne_of_gt (hD.trans_le hy.1)

/-- Variation bound given by the sum of the atomic and continuous variations. -/
def smoothSideVariation (X d v : ℕ) (D : ℝ) (cut : Set ℝ) (useLog : Bool) : ℝ :=
  (∑ n ∈ (DS5Plan.dyad X D).filter (fun n : ℕ => (n : ℝ) ∈ cut ∧ d ∣ n ∧ (n / d).Coprime v),
    ‖DS5Plan.smooth useLog n‖) +
    (Nat.totient v : ℝ) / ((v : ℝ) * d) *
      ∫ u in Ico D (min (2 * D) (x (Y X))) ∩ cut, ‖DS5Plan.smooth useLog u‖

/-- A polynomial bound for the variation that is uniform in the masks and subinterval. -/
theorem smoothSideVariation_le (X d v : ℕ) (hX : 3 ≤ X) (D : ℝ) (hD : 1 ≤ D)
    (cut : Set ℝ) (hcut : MeasurableSet cut) (useLog : Bool) :
    smoothSideVariation X d v D cut useLog ≤ 4 * x X * L X := by
  let A := (DS5Plan.dyad X D).filter (fun n : ℕ => (n : ℝ) ∈ cut ∧ d ∣ n ∧ (n / d).Coprime v)
  let J := Set.Ico D (min (2 * D) (x (Y X))) ∩ cut
  have hN : 1 ≤ x X := by unfold x; exact_mod_cast (show 1 ≤ X by omega)
  have hY : x (Y X) = 2 * x X := by simp [x, Y]
  have hL : 1 ≤ L X := by unfold L; linarith [Real.log_nonneg (by linarith : 1 ≤ 2 * x X)]
  have hnorm (y : ℝ) (hy₁ : 1 ≤ y) (hy₂ : y ≤ x (Y X)) : ‖DS5Plan.smooth useLog y‖ ≤ L X := by
    cases useLog
    · simpa only [DS5Plan.smooth, Bool.false_eq_true, if_false, norm_one] using hL
    · simp only [DS5Plan.smooth, if_true, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg hy₁)]
      rw [hY] at hy₂
      unfold L
      linarith [Real.log_le_log (zero_lt_one.trans_le hy₁) hy₂]
  have hA : A ⊆ Finset.Icc 1 (Y X) := fun _ hn =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
  have hcA : (A.card : ℝ) ≤ 2 * x X := by
    rw [← hY]
    unfold x
    exact_mod_cast (Finset.card_le_card hA).trans (by simp)
  have hfin : (∑ n ∈ A, ‖DS5Plan.smooth useLog (n : ℝ)‖) ≤ (2 * x X) * L X := calc
    _ ≤ ∑ _n ∈ A, L X := Finset.sum_le_sum fun n hn => by
      obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp (hA hn)
      apply hnorm; · exact_mod_cast hl
      unfold x
      exact_mod_cast hr
    _ = (A.card : ℝ) * L X := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcA (zero_le_one.trans hL)
  have hJ : MeasurableSet J := measurableSet_Ico.inter hcut
  have hsub : J ⊆ Icc (0 : ℝ) (x (Y X)) :=
    fun _ hy => ⟨(zero_le_one.trans hD).trans hy.1.1, hy.1.2.le.trans (min_le_right ..)⟩
  have hsub' : J ⊆ Icc D (2 * D) := fun _ hy => ⟨hy.1.1, hy.1.2.le.trans (min_le_left ..)⟩
  have hJV : volume J ≤ ENNReal.ofReal (2 * x X) := by
    apply (measure_mono hsub).trans_eq
    rw [Real.volume_Icc, sub_zero, hY]
  let : IsFiniteMeasure (volume.restrict J) :=
    isFiniteMeasure_restrict.mpr (hJV.trans_lt ENNReal.ofReal_lt_top).ne
  have hi : (∫ y in J, ‖DS5Plan.smooth useLog y‖) ≤ (2 * x X) * L X := calc
    _ ≤ ∫ _ : ℝ in J, L X := by
      apply integral_mono_ae ((smooth_integrable (zero_lt_one.trans_le hD) useLog).mono_set hsub').norm
        (integrable_const _)
      exact (ae_restrict_iff' hJ).mpr (.of_forall fun y hy => hnorm y (hD.trans hy.1.1) (hsub hy).2)
    _ = (volume J).toReal * L X := by rw [setIntegral_const, measureReal_def, smul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hL)
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hJV).trans_eq (ENNReal.toReal_ofReal (by positivity))
  have hφ : (Nat.totient v : ℝ) / ((v : ℝ) * d) ≤ 1 := by
    by_cases hv : v = 0
    · simp [hv]
    by_cases hd : d = 0
    · simp [hd]
    have hv' : 0 < (v : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hv
    have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
    apply (div_le_one (mul_pos hv' (zero_lt_one.trans_le hd'))).mpr
    exact (show (Nat.totient v : ℝ) ≤ v by exact_mod_cast Nat.totient_le v).trans
      (le_mul_of_one_le_right hv'.le hd')
  change (∑ n ∈ A, ‖DS5Plan.smooth useLog (n : ℝ)‖) +
      (Nat.totient v : ℝ) / ((v : ℝ) * d) * (∫ y in J, ‖DS5Plan.smooth useLog y‖) ≤ _
  calc
    _ ≤ (2 * x X) * L X + 1 * ((2 * x X) * L X) :=
      add_le_add hfin (mul_le_mul hφ hi (integral_nonneg fun _ => norm_nonneg _) zero_le_one)
    _ = _ := by ring

/-- A smooth-side discrepancy is an integral over its finite atomic and continuous carrier. -/
theorem smoothError_measure (X d v : ℕ) (D : ℝ) (hD : 0 < D) (cut : Set ℝ) (hcut : MeasurableSet cut)
    (useLog : Bool) : ∃ (μ : Measure ℝ) (g : ℝ → ℂ), IsFiniteMeasure μ ∧ Measurable g ∧ Integrable g μ ∧
      (∫ y, ‖g y‖ ∂μ) ≤ smoothSideVariation X d v D cut useLog ∧
      ∀ (f : ℝ → ℂ) (K : ℝ), Measurable f → (∀ y, ‖f y‖ ≤ K) →
        DS5Plan.smoothError X D cut useLog d v f = ∫ y, g y * f y ∂μ := by
  let A := (DS5Plan.dyad X D).filter (fun n : ℕ => (n : ℝ) ∈ cut ∧ d ∣ n ∧ (n / d).Coprime v)
  let AS := (A.image (fun n : ℕ => (n : ℝ)) : Set ℝ)
  let J := Ico D (min (2 * D) (x (Y X))) ∩ cut
  let μa : Measure ℝ := ∑ n ∈ A, Measure.dirac (n : ℝ)
  let μc := volume.restrict J
  let c : ℂ := (((Nat.totient v : ℝ) / ((v : ℝ) * d) : ℝ) : ℂ)
  let b := DS5Plan.smooth useLog
  let g (y : ℝ) := if y ∈ AS then b y else -c * b y
  have hJ : MeasurableSet J := measurableSet_Ico.inter hcut
  have hAS : MeasurableSet AS := (Finset.finite_toSet _).measurableSet
  have hsub : J ⊆ Icc D (2 * D) := fun _ hy => ⟨hy.1.1, hy.1.2.le.trans (min_le_left _ _)⟩
  let : IsFiniteMeasure μa := inferInstanceAs (IsFiniteMeasure (∑ n ∈ A, Measure.dirac (n : ℝ)))
  let : IsFiniteMeasure μc := isFiniteMeasure_restrict.mpr
    ((measure_mono hsub).trans_lt isCompact_Icc.measure_lt_top).ne
  have hgm : Measurable g := (smooth_measurable useLog).piecewise hAS
    ((smooth_measurable useLog).const_mul (-c))
  have hμanull : volume AS = 0 := (Finset.finite_toSet _).measure_zero _
  have hμcnull : μc AS = 0 := by
    apply le_antisymm _ bot_le
    exact (Measure.restrict_le_self (s := J) (μ := volume) AS).trans hμanull.le
  have hae : g =ᵐ[μc] fun y => -c * b y := by
    filter_upwards [show ∀ᵐ y ∂μc, y ∉ AS from ae_iff.mpr (by simpa using hμcnull)] with y hy
    exact if_neg hy
  have hbcont : Integrable b μc := (smooth_integrable hD useLog).mono_set hsub
  have hgi : Integrable g μc := (hbcont.const_mul (-c)).congr hae.symm
  have hga : Integrable g μa := integrable_finsetSum_measure.mpr (fun _ _ => integrable_dirac (by simp))
  have hval (n : ℕ) (hn : n ∈ A) : g n = b n := if_pos (Finset.mem_image.mpr ⟨n, hn, rfl⟩)
  have hvar : (∫ y, ‖g y‖ ∂(μa + μc)) ≤ smoothSideVariation X d v D cut useLog := by
    rw [integral_add_measure hga.norm hgi.norm]
    have hd : (∫ y, ‖g y‖ ∂μa) = ∑ n ∈ A, ‖b (n : ℝ)‖ := by
      change (∫ y, ‖g y‖ ∂(∑ n ∈ A, Measure.dirac (n : ℝ))) = _
      rw [integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp))]
      exact Finset.sum_congr rfl fun n hn => by rw [integral_dirac, hval n hn]
    have hc : (∫ y, ‖g y‖ ∂μc) = ((Nat.totient v : ℝ) / ((v : ℝ) * d)) * ∫ y, ‖b y‖ ∂μc := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hae] with y hy
      rw [hy, norm_mul, norm_neg, show ‖c‖ = (Nat.totient v : ℝ) / ((v : ℝ) * d) by
        simp only [c, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity :
          0 ≤ (Nat.totient v : ℝ) / ((v : ℝ) * d))]]
    rw [hd, hc]
    exact le_rfl
  refine ⟨μa + μc, g, inferInstance, hgm, hga.add_measure hgi, hvar, fun f K hf hfK => ?_⟩
  have hfa : Integrable (fun y => g y * f y) μa := hga.mul_bdd hf.aestronglyMeasurable (.of_forall hfK)
  have hfc : Integrable (fun y => g y * f y) μc := hgi.mul_bdd hf.aestronglyMeasurable (.of_forall hfK)
  rw [integral_add_measure hfa hfc]
  have hd : (∫ y, g y * f y ∂μa) = ∑ n ∈ A, b (n : ℝ) * f n := by
    change (∫ y, g y * f y ∂(∑ n ∈ A, Measure.dirac (n : ℝ))) = _
    rw [integral_finsetSum_measure (fun _ _ => integrable_dirac (lt_top_iff_ne_top.mpr enorm_ne_top))]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [integral_dirac, hval n hn]
  have hc : (∫ y, g y * f y ∂μc) = -c * ∫ y in J, b y * f y := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hae] with y hy
    rw [hy, mul_assoc]
  rw [hd, hc]
  simp only [DS5Plan.smoothError, A, Finset.sum_filter, b, c, J, neg_mul, sub_eq_add_neg]

set_option maxHeartbeats 1200000 in
/-- The principal product has a finite carrier on any measurable set containing its cutoff. -/
theorem centeredPrincipal_measure_on (X q : ℕ) (b : DS5Plan.TwoSmoothBox) (d : ℕ × ℕ × ℕ)
    (hleft : 0 < b.left) (hright : 0 < b.right)
    (hv : MeasurableSet b.vCut) (hw : MeasurableSet b.wCut) (hcut : MeasurableSet b.productCut)
    {s : Set ℝ} (hsm : MeasurableSet s) (hsup : b.productCut ⊆ s) :
    ∃ (μ : Measure ℝ) (g : ℝ → ℂ), IsFiniteMeasure μ ∧ Integrable g μ ∧
      μ sᶜ = 0 ∧ RepresentsCenteredPrincipal X q b d μ g ∧
      (∫ y, ‖g y‖ ∂μ) ≤
        (∑ n ∈ (DS5Plan.dyad X b.short).filter (fun n : ℕ =>
          (n : ℝ) ∈ b.nCut ∧ d.1 ∣ n ∧ (n / d.1).Coprime (q / d.1)), ‖b.c n‖) *
        smoothSideVariation X d.2.1 (q / d.2.1) b.left b.vCut b.leftLog *
        smoothSideVariation X d.2.2 (q / d.2.2) b.right b.wCut b.rightLog := by
  obtain ⟨μ₁, g₁, hμ₁, hg₁m, hg₁, hV₁, h₁⟩ :=
    smoothError_measure X d.2.1 (q / d.2.1) b.left hleft b.vCut hv b.leftLog
  obtain ⟨μ₂, g₂, hμ₂, hg₂m, hg₂, hV₂, h₂⟩ :=
    smoothError_measure X d.2.2 (q / d.2.2) b.right hright b.wCut hw b.rightLog
  let : IsFiniteMeasure μ₁ := hμ₁
  let : IsFiniteMeasure μ₂ := hμ₂
  let A := (DS5Plan.dyad X b.short).filter fun n : ℕ =>
    (n : ℝ) ∈ b.nCut ∧ d.1 ∣ n ∧ (n / d.1).Coprime (q / d.1)
  let μ₀ : Measure ℕ := ∑ n ∈ A, Measure.dirac n
  let : IsFiniteMeasure μ₀ := inferInstanceAs (IsFiniteMeasure (∑ n ∈ A, Measure.dirac n))
  let Ω := ℕ × (ℝ × ℝ)
  let p : Ω → ℝ := fun z => (z.1 : ℝ) * z.2.1 * z.2.2
  let w : Ω → ℂ := fun z => b.c z.1 * (g₁ z.2.1 * g₂ z.2.2)
  let ν₀ := μ₀.prod (μ₁.prod μ₂)
  let J := p ⁻¹' b.productCut
  let ν := ν₀.restrict J
  have hp : Measurable p := ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
    measurable_fst |>.mul measurable_snd.fst).mul measurable_snd.snd
  have hJ : MeasurableSet J := hp hcut
  have hg₀ : Integrable b.c μ₀ := integrable_finsetSum_measure.mpr (fun _ _ => integrable_dirac (by simp))
  have hw₀ : Integrable w ν₀ := hg₀.mul_prod (hg₁.mul_prod hg₂)
  have hwν : Integrable w ν := hw₀.integrableOn
  have hνpos : ν (p ⁻¹' sᶜ) = 0 := by
    rw [Measure.restrict_apply (hp hsm.compl)]
    have h : (p ⁻¹' sᶜ) ∩ J = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun z hz => hz.1 (hsup hz.2))
    rw [h, measure_empty]
  obtain ⟨g, hgi, hs, hvar, hrep⟩ := push_finite_density (μ := ν) hwν hp hsm hνpos
  refine ⟨ν.map p, g, inferInstance, hgi, hs, ?_, ?_⟩
  · intro f hf hb
    let F : Ω → ℂ := J.indicator (f ∘ p)
    have hF : Measurable F := (hf.comp hp).indicator hJ
    have hFb (z : Ω) : ‖F z‖ ≤ 1 := by
      by_cases hz : z ∈ J <;> simp [F, hz, hb]
    have hi : Integrable (fun z => w z * F z) ν₀ := hw₀.mul_bdd hF.aestronglyMeasurable (.of_forall hFb)
    rw [hrep f hf hb]
    have hcutEq : (∫ z, w z * f (p z) ∂ν) = ∫ z, w z * F z ∂ν₀ := by
      rw [← integral_indicator hJ]
      apply integral_congr_ae
      filter_upwards with z
      by_cases hz : z ∈ J <;> simp [F, hz]
    rw [hcutEq, integral_prod _ hi]
    change centeredPrincipal X q b d f =
      ∫ n, (∫ uv, w (n, uv) * F (n, uv) ∂μ₁.prod μ₂) ∂(∑ n ∈ A, Measure.dirac n)
    rw [integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp))]
    simp only [integral_dirac]
    unfold centeredPrincipal
    rw [← Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    let Fn : ℝ × ℝ → ℂ := fun uv => F (n, uv)
    have hFn : Measurable Fn := hF.comp (measurable_const.prodMk measurable_id)
    have hFnI : Integrable (fun uv : ℝ × ℝ => g₁ uv.1 * g₂ uv.2 * Fn uv) (μ₁.prod μ₂) :=
      (hg₁.mul_prod hg₂).mul_bdd hFn.aestronglyMeasurable (.of_forall fun uv => hFb (n, uv))
    have hu (u : ℝ) : Measurable (fun v => Fn (u, v)) := hFn.comp (measurable_const.prodMk measurable_id)
    let inner (u : ℝ) := ∫ v, g₂ v * Fn (u, v) ∂μ₂
    have hInner : Measurable inner :=
      ((hg₂m.comp measurable_snd).mul hFn).stronglyMeasurable.integral_prod_right'.measurable
    have hInnerB (u : ℝ) : ‖inner u‖ ≤ ∫ v, ‖g₂ v‖ ∂μ₂ := by
      refine (norm_integral_le_integral_norm _).trans ?_
      apply integral_mono ((hg₂.mul_bdd (hu u).aestronglyMeasurable (.of_forall fun v => hFb (n, u, v))).norm) hg₂.norm
      intro v
      simpa only [norm_mul, mul_one] using mul_le_mul_of_nonneg_left (hFb (n, u, v)) (norm_nonneg (g₂ v))
    have hInnerEq (u : ℝ) : DS5Plan.smoothError X b.right b.wCut b.rightLog d.2.2 (q / d.2.2)
        (fun v => if (n : ℝ) * u * v ∈ b.productCut then f ((n : ℝ) * u * v) else 0) = inner u :=
      h₂ (fun v => Fn (u, v)) 1 (hu u) (fun v => hFb (n, u, v))
    simp_rw [hInnerEq]
    rw [h₁ inner _ hInner hInnerB]
    calc
      _ = b.c n * ∫ uv, g₁ uv.1 * g₂ uv.2 * Fn uv ∂μ₁.prod μ₂ := by
        rw [integral_prod _ hFnI]
        congr 1
        apply integral_congr_ae
        filter_upwards with u
        simp only [inner, mul_assoc, integral_const_mul]
      _ = _ := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with uv
        simp [w, Fn, mul_assoc]
  · have hwfull : (∫ z, ‖w z‖ ∂ν₀) =
        (∑ n ∈ A, ‖b.c n‖) * (∫ u, ‖g₁ u‖ ∂μ₁) * ∫ v, ‖g₂ v‖ ∂μ₂ := by
      simp only [w, norm_mul]
      change (∫ z, ‖b.c z.1‖ * (‖g₁ z.2.1‖ * ‖g₂ z.2.2‖) ∂μ₀.prod (μ₁.prod μ₂)) = _
      rw [integral_prod_mul (fun n : ℕ => ‖b.c n‖) (fun uv : ℝ × ℝ => ‖g₁ uv.1‖ * ‖g₂ uv.2‖),
        integral_prod_mul (fun u => ‖g₁ u‖) (fun v => ‖g₂ v‖)]
      change (∫ n, ‖b.c n‖ ∂(∑ n ∈ A, Measure.dirac n)) * _ = _
      rw [integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp))]
      simp only [integral_dirac, mul_assoc]
    calc
      _ ≤ ∫ z, ‖w z‖ ∂ν := hvar
      _ ≤ ∫ z, ‖w z‖ ∂ν₀ := setIntegral_le_integral hw₀.norm (.of_forall fun _ => norm_nonneg _)
      _ = _ := hwfull
      _ ≤ _ := by
        have hn : 0 ≤ ∑ n ∈ A, ‖b.c n‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
        have hV : 0 ≤ smoothSideVariation X d.2.1 (q / d.2.1) b.left b.vCut b.leftLog :=
          (integral_nonneg fun _ => norm_nonneg _).trans hV₁
        exact mul_le_mul (mul_le_mul_of_nonneg_left hV₁ hn) hV₂
          (integral_nonneg fun _ => norm_nonneg _) (mul_nonneg hn hV)

/-- The sharp-cutoff principal product has a finite carrier on the local Fourier interval. -/
theorem centeredPrincipal_measure (X q : ℕ) (b : DS5Plan.TwoSmoothBox) (d : ℕ × ℕ × ℕ)
    (hleft : 0 < b.left) (hright : 0 < b.right)
    (hv : MeasurableSet b.vCut) (hw : MeasurableSet b.wCut) (hcut : MeasurableSet b.productCut)
    (hsup : b.productCut ⊆ Icc (x X / 16) (4 * x X)) :
    ∃ (μ : Measure ℝ) (g : ℝ → ℂ), IsFiniteMeasure μ ∧ Integrable g μ ∧
      μ (Icc (x X / 16) (4 * x X))ᶜ = 0 ∧ RepresentsCenteredPrincipal X q b d μ g ∧
      (∫ y, ‖g y‖ ∂μ) ≤
        (∑ n ∈ (DS5Plan.dyad X b.short).filter (fun n : ℕ =>
          (n : ℝ) ∈ b.nCut ∧ d.1 ∣ n ∧ (n / d.1).Coprime (q / d.1)), ‖b.c n‖) *
        smoothSideVariation X d.2.1 (q / d.2.1) b.left b.vCut b.leftLog *
        smoothSideVariation X d.2.2 (q / d.2.2) b.right b.wCut b.rightLog :=
  centeredPrincipal_measure_on X q b d hleft hright hv hw hcut measurableSet_Icc hsup

end

end Goldbach.DoubleSieve5LocalFourier

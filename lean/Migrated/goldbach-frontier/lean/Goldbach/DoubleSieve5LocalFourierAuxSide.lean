import Goldbach.DoubleSieve5LocalFourierAuxContinuous
import Goldbach.DoubleSieve5LocalFourierAuxMasks
import Goldbach.DoubleSieve5LocalFourierAuxProduct

/-! The individual side operators and their bounds in divided units. -/

namespace Goldbach.DoubleSieve5LocalFourier

open Finset MeasureTheory DS5Plan
open scoped Classical

noncomputable section

/-- The atomic indices in a clipped dyad and a prescribed gcd mask. -/
def maskedAtoms (X d v : ℕ) (D : ℝ) (cut : Set ℝ) : Finset ℕ :=
  (dyad X D).filter (fun n : ℕ => (n : ℝ) ∈ cut ∧ d ∣ n ∧ (n / d).Coprime v)

/-- The unsubtracted atomic part of a smooth side. -/
def atomicSide (X d v : ℕ) (D : ℝ) (cut : Set ℝ) (useLog : Bool) (f : ℝ → ℂ) : ℂ :=
  ∑ n ∈ maskedAtoms X d v D cut, smooth useLog n * f n

theorem smoothError_eq_sub (X d v : ℕ) (D : ℝ) (cut : Set ℝ) (useLog : Bool) (f : ℝ → ℂ) :
    smoothError X D cut useLog d v f =
      atomicSide X d v D cut useLog f - continuousSide X d v D cut useLog f := by
  simp only [smoothError, atomicSide, continuousSide, maskedAtoms, Finset.sum_filter]

theorem maskedAtoms_card_le (X d v : ℕ) {D : ℝ} (hD : 0 ≤ D) (hd : 0 < d) (cut : Set ℝ) :
    ((maskedAtoms X d v D cut).card : ℝ) ≤ 2 * (D / d) :=
  masked_dyad_card_le X d hD hd (Finset.filter_subset ..)
    (fun _ hn => (Finset.mem_filter.mp hn).2.2.1)

private theorem atomic_variation (X d v : ℕ) (hX : 3 ≤ X) {D : ℝ} (hD : 1 ≤ D) (hd : 0 < d)
    (cut : Set ℝ) (useLog : Bool) :
    (∑ n ∈ maskedAtoms X d v D cut, ‖smooth useLog (n : ℝ)‖) ≤ 2 * (D / d) * L X := by
  calc
    _ ≤ ∑ _n ∈ maskedAtoms X d v D cut, L X := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hn₁, hn₂⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
      exact smooth_weight_le X useLog (by exact_mod_cast hn₁) (by unfold x; exact_mod_cast hn₂)
    _ = ((maskedAtoms X d v D cut).card : ℝ) * L X := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (maskedAtoms_card_le X d v (zero_le_one.trans hD) hd cut)
      (zero_le_one.trans (smooth_height_le_log X hX))

theorem atomicSide_norm_le (X d v : ℕ) (hX : 3 ≤ X) {D M : ℝ} (hD : 1 ≤ D) (hd : 0 < d)
    (cut : Set ℝ) (useLog : Bool) (f : ℝ → ℂ) (hf : ∀ y, ‖f y‖ ≤ M) :
    ‖atomicSide X d v D cut useLog f‖ ≤ (2 * (D / d) * L X) * M := by
  unfold atomicSide
  calc
    _ ≤ ∑ n ∈ maskedAtoms X d v D cut, ‖smooth useLog (n : ℝ) * f n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ maskedAtoms X d v D cut, ‖smooth useLog (n : ℝ)‖ * M := by
      exact Finset.sum_le_sum (fun n _ => by rw [norm_mul]; gcongr; exact hf n)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (atomic_variation X d v hX hD hd cut useLog)
        ((norm_nonneg (f 0)).trans (hf 0))

theorem smooth_integrable_box_side (X : ℕ) {D : ℝ} (hD : 0 < D) (cut : Set ℝ)
    (useLog : Bool) :
    IntegrableOn (smooth useLog) (Set.Ico D (min (2 * D) (x (Y X))) ∩ cut) := by
  have hsub : Set.Ico D (min (2 * D) (x (Y X))) ∩ cut ⊆ Set.Icc D (2 * D) :=
    fun _ hu => ⟨hu.1.1, hu.1.2.le.trans (min_le_left _ _)⟩
  refine IntegrableOn.mono_set ?_ hsub
  apply ContinuousOn.integrableOn_compact isCompact_Icc
  cases useLog
  · exact continuousOn_const
  · exact Complex.continuous_ofReal.comp_continuousOn
      (Real.continuousOn_log.mono fun y hy => (hD.trans_le hy.1).ne')

theorem smoothSideVariation_div_le (X d v : ℕ) (hX : 3 ≤ X) {D : ℝ} (hD : 1 ≤ D)
    (hd : 0 < d) (cut : Set ℝ) (hcut : MeasurableSet cut) (useLog : Bool) :
    smoothSideVariation X d v D cut useLog ≤ 3 * (D / d) * L X := by
  let J := Set.Ico D (min (2 * D) (x (Y X))) ∩ cut
  have hJ : MeasurableSet J := measurableSet_Ico.inter hcut
  have hsub : J ⊆ Set.Icc D (2 * D) :=
    fun _ hu => ⟨hu.1.1, hu.1.2.le.trans (min_le_left _ _)⟩
  have hV : volume J < ⊤ := (measure_mono hsub).trans_lt isCompact_Icc.measure_lt_top
  let : IsFiniteMeasure (volume.restrict J) := isFiniteMeasure_restrict.mpr hV.ne
  have hφ : (Nat.totient v : ℝ) / ((v : ℝ) * d) ≤ 1 / (d : ℝ) := by
    rw [← div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    by_cases hv : v = 0
    · simp [hv]
    exact (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hv)).mpr
      (by exact_mod_cast Nat.totient_le v)
  have hL := zero_le_one.trans (smooth_height_le_log X hX)
  have hI : (∫ u in J, ‖smooth useLog u‖) ≤ D * L X := calc
    _ ≤ ∫ _ : ℝ in J, L X := by
      apply integral_mono_ae (smooth_integrable_box_side X (zero_lt_one.trans_le hD) cut useLog).norm
        (integrable_const _)
      exact (ae_restrict_iff' hJ).mpr (.of_forall fun u hu => smooth_weight_le X useLog
        (hD.trans hu.1.1) (hu.1.2.le.trans (min_le_right _ _)))
    _ = volume.real J * L X := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hL
      refine (measureReal_mono hsub isCompact_Icc.measure_lt_top.ne).trans_eq ?_
      rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * D - D)]
      ring
  calc
    _ ≤ 2 * (D / d) * L X + (1 / (d : ℝ)) * (D * L X) := add_le_add
      (atomic_variation X d v hX hD hd cut useLog) (mul_le_mul hφ hI (integral_nonneg (fun _ => norm_nonneg _)) (by positivity))
    _ = _ := by ring

theorem smoothError_norm_le (X d v : ℕ) {D M : ℝ} (hD : 0 < D) (cut : Set ℝ)
    (hcut : MeasurableSet cut) (useLog : Bool) (f : ℝ → ℂ) (hfm : Measurable f)
    (hf : ∀ y, ‖f y‖ ≤ M) :
    ‖smoothError X D cut useLog d v f‖ ≤ smoothSideVariation X d v D cut useLog * M := by
  obtain ⟨μ, g, _, _, hg, hV, hrep⟩ := smoothError_measure X d v D hD cut hcut useLog
  have hM := (norm_nonneg (f 0)).trans (hf 0)
  rw [hrep f M hfm hf]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ y, ‖g y‖ * M ∂μ := by
      apply integral_mono (hg.mul_bdd hfm.aestronglyMeasurable (.of_forall hf)).norm (hg.norm.mul_const _)
      exact fun y => by
        change ‖g y * f y‖ ≤ ‖g y‖ * M
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hf y) (norm_nonneg _)
    _ = (∫ y, ‖g y‖ ∂μ) * M := by rw [integral_mul_const]
    _ ≤ _ := mul_le_mul_of_nonneg_right hV hM

/-- Fubini for the continuous side and the discrepancy on the other side. -/
theorem continuousSide_smoothError_swap (X d₁ v₁ d₂ v₂ : ℕ) {D₁ D₂ : ℝ}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (cut₁ cut₂ : Set ℝ) (hc₂ : MeasurableSet cut₂)
    (log₁ log₂ : Bool) (F : ℝ × ℝ → ℂ) (hFm : Measurable F) (hF : ∀ uv, ‖F uv‖ ≤ 1) :
    continuousSide X d₁ v₁ D₁ cut₁ log₁
        (fun u => smoothError X D₂ cut₂ log₂ d₂ v₂ (fun v => F (u,v))) =
      smoothError X D₂ cut₂ log₂ d₂ v₂
        (fun v => continuousSide X d₁ v₁ D₁ cut₁ log₁ (fun u => F (u,v))) := by
  obtain ⟨μ₂, g₂, h₂fin, hg₂m, hg₂, _, h₂⟩ := smoothError_measure X d₂ v₂ D₂ hD₂ cut₂ hc₂ log₂
  let J := Set.Ico D₁ (min (2 * D₁) (x (Y X))) ∩ cut₁
  let μ₁ := volume.restrict J
  have hJ : volume J < ⊤ := (measure_mono (show J ⊆ Set.Icc D₁ (2 * D₁) from
    fun _ hu => ⟨hu.1.1, hu.1.2.le.trans (min_le_left _ _)⟩)).trans_lt isCompact_Icc.measure_lt_top
  let : IsFiniteMeasure μ₁ := isFiniteMeasure_restrict.mpr hJ.ne
  let : IsFiniteMeasure μ₂ := h₂fin
  let c : ℂ := (((Nat.totient v₁ : ℝ) / ((v₁ : ℝ) * d₁) : ℝ) : ℂ)
  let g₁ := smooth log₁
  have hg₁ : Integrable g₁ μ₁ := smooth_integrable_box_side X hD₁ cut₁ log₁
  have hg₁m : Measurable g₁ := by
    cases log₁
    · exact measurable_const
    · exact Complex.continuous_ofReal.measurable.comp Real.measurable_log
  have hm (u : ℝ) : Measurable (fun v => F (u,v)) := hFm.comp (measurable_const.prodMk measurable_id)
  have hin (v : ℝ) : Integrable (fun u => g₁ u * F (u,v)) μ₁ :=
    hg₁.mul_bdd (hFm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (.of_forall fun u => hF (u,v))
  have hInB (v : ℝ) : ‖∫ u, g₁ u * F (u,v) ∂μ₁‖ ≤ ∫ u, ‖g₁ u‖ ∂μ₁ := by
    refine (norm_integral_le_integral_norm _).trans (integral_mono (hin v).norm hg₁.norm fun u => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hF (u,v))
  let G (v : ℝ) := c * ∫ u, g₁ u * F (u,v) ∂μ₁
  have hGm : Measurable G := ((hg₁m.comp measurable_fst).mul hFm).stronglyMeasurable.integral_prod_left'.measurable.const_mul c
  have hGB (v : ℝ) : ‖G v‖ ≤ ‖c‖ * ∫ u, ‖g₁ u‖ ∂μ₁ := by
    dsimp only [G]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hInB v) (norm_nonneg _)
  change c * (∫ u, g₁ u * smoothError X D₂ cut₂ log₂ d₂ v₂ (fun v => F (u,v)) ∂μ₁) =
    smoothError X D₂ cut₂ log₂ d₂ v₂ G
  rw [h₂ G _ hGm hGB]
  simp_rw [fun u => h₂ (fun v => F (u,v)) 1 (hm u) (fun v => hF (u,v))]
  have hP : Integrable (fun uv : ℝ × ℝ => g₁ uv.1 * g₂ uv.2 * F uv) (μ₁.prod μ₂) :=
    (hg₁.mul_prod hg₂).mul_bdd hFm.aestronglyMeasurable (.of_forall hF)
  have hs := integral_integral_swap (f := fun (u v : ℝ) => g₁ u * g₂ v * F (u,v)) hP
  simp only [mul_assoc, integral_const_mul] at hs
  rw [hs, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  change c * (∫ u, g₁ u * (g₂ v * F (u,v)) ∂μ₁) =
    g₂ v * (c * ∫ u, g₁ u * F (u,v) ∂μ₁)
  simp only [mul_left_comm (g₁ _) (g₂ v), integral_const_mul, mul_left_comm c (g₂ v)]

theorem continuousSide_right_measurable (X d v : ℕ) (D : ℝ) (cut : Set ℝ) (logWeight : Bool)
    {F : ℝ × ℝ → ℂ} (hFm : Measurable F) :
    Measurable (fun w : ℝ => continuousSide X d v D cut logWeight (fun u => F (u,w))) := by
  have hgm : Measurable (smooth logWeight) := by
    cases logWeight
    · exact measurable_const
    · exact Complex.continuous_ofReal.measurable.comp Real.measurable_log
  let μ := volume.restrict (Set.Ico D (min (2 * D) (x (Y X))) ∩ cut)
  exact (((hgm.comp measurable_fst).mul hFm).stronglyMeasurable.integral_prod_left'
    (μ := μ)).measurable.const_mul _

/-- The difference between the atomic product and the doubly centered product, with the
continuous factor innermost in each term. -/
theorem mixed_side_eq (X d₁ v₁ d₂ v₂ : ℕ) {D₁ D₂ : ℝ}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (cut₁ cut₂ : Set ℝ) (hc₂ : MeasurableSet cut₂)
    (log₁ log₂ : Bool) (F : ℝ × ℝ → ℂ) (hFm : Measurable F) (hF : ∀ uv, ‖F uv‖ ≤ 1) :
    let A₁ := atomicSide X d₁ v₁ D₁ cut₁ log₁
    let A₂ := atomicSide X d₂ v₂ D₂ cut₂ log₂
    let E₁ := smoothError X D₁ cut₁ log₁ d₁ v₁
    let E₂ := smoothError X D₂ cut₂ log₂ d₂ v₂
    let C₁ := continuousSide X d₁ v₁ D₁ cut₁ log₁
    let C₂ := continuousSide X d₂ v₂ D₂ cut₂ log₂
    A₁ (fun u => A₂ (fun v => F (u,v))) - E₁ (fun u => E₂ (fun v => F (u,v))) =
      A₁ (fun u => C₂ (fun v => F (u,v))) + E₂ (fun v => C₁ (fun u => F (u,v))) := by
  let A₁ := atomicSide X d₁ v₁ D₁ cut₁ log₁
  let A₂ := atomicSide X d₂ v₂ D₂ cut₂ log₂
  let E₁ := smoothError X D₁ cut₁ log₁ d₁ v₁
  let E₂ := smoothError X D₂ cut₂ log₂ d₂ v₂
  let C₁ := continuousSide X d₁ v₁ D₁ cut₁ log₁
  let C₂ := continuousSide X d₂ v₂ D₂ cut₂ log₂
  change A₁ (fun u => A₂ (fun v => F (u,v))) - E₁ (fun u => E₂ (fun v => F (u,v))) =
    A₁ (fun u => C₂ (fun v => F (u,v))) + E₂ (fun v => C₁ (fun u => F (u,v)))
  have hswap : C₁ (fun u => E₂ (fun v => F (u,v))) = E₂ (fun v => C₁ (fun u => F (u,v))) :=
    continuousSide_smoothError_swap X d₁ v₁ d₂ v₂ hD₁ hD₂ cut₁ cut₂ hc₂ log₁ log₂ F hFm hF
  have hA : A₁ (fun u => A₂ (fun v => F (u,v))) - A₁ (fun u => E₂ (fun v => F (u,v))) =
      A₁ (fun u => C₂ (fun v => F (u,v))) := by
    simp only [A₁, A₂, C₂, E₂, smoothError_eq_sub, atomicSide, mul_sub, sum_sub_distrib, sub_sub_cancel]
  rw [show E₁ (fun u => E₂ (fun v => F (u,v))) =
    A₁ (fun u => E₂ (fun v => F (u,v))) - C₁ (fun u => E₂ (fun v => F (u,v))) from
      smoothError_eq_sub X d₁ v₁ D₁ cut₁ log₁ _]
  calc
    _ = (A₁ (fun u => A₂ (fun v => F (u,v))) - A₁ (fun u => E₂ (fun v => F (u,v)))) +
        C₁ (fun u => E₂ (fun v => F (u,v))) := by ring
    _ = _ := by rw [hA, hswap]

end

end Goldbach.DoubleSieve5LocalFourier

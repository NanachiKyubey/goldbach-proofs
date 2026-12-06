import Goldbach.DoubleSieve5Defs
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-! A finite positive carrier for an integrable signed or complex density in logarithmic coordinates. -/

namespace Goldbach.DoubleSieve5LocalFourier

open MeasureTheory Set Filter
open scoped ContDiff FourierTransform NNReal ENNReal RealInnerProductSpace

noncomputable section

/-- Absorb the absolute density into the measure before taking logarithmic coordinates. -/
theorem finite_log_measure {X : ℝ} (hX : 0 < X) {μ : Measure ℝ} {g : ℝ → ℂ}
    (hg : Integrable g μ) (hs : μ (Icc (X / 16) (4 * X))ᶜ = 0) :
    ∃ (ν : Measure ℝ) (G : ℝ → ℂ), IsFiniteMeasure ν ∧ Measurable G ∧
      Integrable G ν ∧ (∀ᵐ z ∂ν, Real.exp z ∈ Icc (1 / 16 : ℝ) 4) ∧
      (∫ z, ‖G z‖ ∂ν) ≤ (∫ y, ‖g y‖ ∂μ) ∧
      ∀ f : ℝ → ℂ, Measurable f →
        (∫ z, G z * f z ∂ν) = ∫ y, g y * f (Real.log (y / X)) ∂μ := by
  let g₁ := hg.aestronglyMeasurable.mk g
  have hgm : Measurable g₁ := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hgg : g =ᵐ[μ] g₁ := hg.aestronglyMeasurable.ae_eq_mk
  have hg₁ : Integrable g₁ μ := hg.congr hgg
  let v : ℝ → ℝ≥0 := fun y => ‖g₁ y‖₊
  have hv : Measurable v := hgm.nnnorm
  let ν₁ := μ.withDensity (fun y => (v y : ℝ≥0∞))
  let : IsFiniteMeasure ν₁ := by
    constructor
    change (μ.withDensity (fun y => (v y : ℝ≥0∞))) univ < ⊤
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact hg₁.hasFiniteIntegral
  let logScale (y : ℝ) := Real.log (y / X)
  let expScale (z : ℝ) := X * Real.exp z
  let ν := ν₁.map logScale
  have hl : Measurable logScale := Real.measurable_log.comp (measurable_id.div_const _)
  have he : Measurable expScale := Real.measurable_exp.const_mul X
  let : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure (ν₁.map logScale))
  let N (y : ℝ) := g₁ y / (‖g₁ y‖ : ℂ)
  have hNm : Measurable N := hgm.div (Complex.continuous_ofReal.measurable.comp hgm.norm)
  let G := N ∘ expScale
  have hGm : Measurable G := hNm.comp he
  have hpos : ∀ᵐ y ∂ν₁, y ∈ Icc (X / 16) (4 * X) := by
    apply (withDensity_absolutelyContinuous μ _).ae_le
    exact ae_iff.mpr hs
  have hratio (y : ℝ) (hy : y ∈ Icc (X / 16) (4 * X)) : y / X ∈ Icc (1 / 16 : ℝ) 4 := by
    exact ⟨(le_div_iff₀ hX).mpr (by linarith [hy.1]), (div_le_iff₀ hX).mpr hy.2⟩
  have hrep (y : ℝ) (hy : y ∈ Icc (X / 16) (4 * X)) : expScale (logScale y) = y := by
    dsimp [expScale, logScale]
    rw [Real.exp_log (div_pos (lt_of_lt_of_le (by positivity) hy.1) hX)]
    field_simp
  have hGbound (z : ℝ) : ‖G z‖ ≤ 1 := by
    change ‖g₁ (expScale z) / (‖g₁ (expScale z)‖ : ℂ)‖ ≤ 1
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact div_self_le_one _
  have hGint : Integrable G ν := (integrable_const (1 : ℝ)).mono' hGm.aestronglyMeasurable
    (.of_forall hGbound)
  refine ⟨ν, G, inferInstance, hGm, hGint, ?_, ?_, fun f hf => ?_⟩
  · rw [ae_map_iff hl.aemeasurable (Real.measurable_exp measurableSet_Icc)]
    filter_upwards [hpos] with y hy
    change Real.exp (Real.log (y / X)) ∈ _
    rw [Real.exp_log (div_pos (lt_of_lt_of_le (by positivity) hy.1) hX)]
    exact hratio y hy
  · calc
      (∫ z, ‖G z‖ ∂ν) ≤ ∫ _ : ℝ, (1 : ℝ) ∂ν :=
        integral_mono hGint.norm (integrable_const _) hGbound
      _ = ∫ _ : ℝ, (1 : ℝ) ∂ν₁ := integral_map hl.aemeasurable aestronglyMeasurable_const
      _ = ∫ y, ‖g y‖ ∂μ := by
        change (∫ _ : ℝ, (1 : ℝ) ∂μ.withDensity (fun y => (v y : ℝ≥0∞))) = _
        rw [integral_withDensity_eq_integral_smul hv]
        apply integral_congr_ae
        filter_upwards [hgg] with y hy
        change ‖g₁ y‖ * 1 = ‖g y‖
        rw [mul_one, hy]
  · change (∫ z, G z * f z ∂ν₁.map logScale) = _
    rw [integral_map (f := fun z => G z * f z) hl.aemeasurable (hGm.mul hf).aestronglyMeasurable]
    have hrewrite : (∫ y, G (logScale y) * f (logScale y) ∂ν₁) =
        ∫ y, N y * f (logScale y) ∂ν₁ := by
      apply integral_congr_ae
      filter_upwards [hpos] with y hy
      simp [G, hrep y hy]
    rw [hrewrite]
    change (∫ y, N y * f (logScale y) ∂μ.withDensity (fun y => (v y : ℝ≥0∞))) = _
    rw [integral_withDensity_eq_integral_smul hv]
    apply integral_congr_ae
    filter_upwards [hgg] with y hy
    rw [hy]
    change (‖g₁ y‖ : ℝ) • (g₁ y / (‖g₁ y‖ : ℂ) * f (logScale y)) = _
    rw [Complex.real_smul]
    by_cases hy₀ : g₁ y = 0
    · simp [hy₀]
    · have hn : (‖g₁ y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy₀)
      field_simp [hn]
      rfl

/-- The positive-sign Fourier transform of a compactly carried complex density is smooth. -/
theorem measure_fourier_smooth {ν : Measure ℝ} {G : ℝ → ℂ} (hG : Integrable G ν)
    (hs : ∀ᵐ z ∂ν, Real.exp z ∈ Icc (1 / 16 : ℝ) 4) :
    ContDiff ℝ ∞ (fun t : ℝ => ∫ z, G z * e (t * z) ∂ν) := by
  let R := max |Real.log (1 / 16)| |Real.log 4|
  have hR : ∀ᵐ z ∂ν, ‖z‖ ≤ R := by
    filter_upwards [hs] with z hz
    have hlo := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 16) hz.1
    have hhi := Real.log_le_log (Real.exp_pos _) hz.2
    rw [Real.log_exp] at hlo hhi
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans
      ((neg_abs_le _).trans hlo), hhi.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  let L := innerSL ℝ (E := ℝ)
  have hdiff := VectorFourier.contDiff_fourierIntegral (L := L) (μ := ν) (f := G) (N := ⊤)
  have hsmooth : ContDiff ℝ ∞ (VectorFourier.fourierIntegral Real.fourierChar ν L.toLinearMap₁₂ G) := by
    apply hdiff
    intro n _
    refine hG.norm.bdd_mul (f := fun z : ℝ => ‖z‖ ^ n) (c := R ^ n) (by fun_prop) ?_
    filter_upwards [hR] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) hz _
  convert hsmooth.comp (contDiff_id.neg : ContDiff ℝ ∞ (fun t : ℝ => -t)) using 1
  funext t
  simp only [Function.comp_apply, id_eq, Real.vector_fourierIntegral_eq_integral_exp_smul]
  congr 1
  funext z
  have hz : L.toLinearMap₁₂ z (-t) = z * (-t) := by
    change inner ℝ z (-t) = _
    rw [Real.inner_apply, mul_comm]
  simp only [hz, smul_eq_mul, e]
  rw [mul_comm (G z)]
  congr 2
  push_cast
  ring

end

end Goldbach.DoubleSieve5LocalFourier

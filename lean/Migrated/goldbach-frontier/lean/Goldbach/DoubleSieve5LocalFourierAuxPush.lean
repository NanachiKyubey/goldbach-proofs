import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! Pushing forward a finite complex density without increasing its total variation. -/

namespace Goldbach.DoubleSieve5LocalFourier

open MeasureTheory Set
open scoped MeasureTheory

noncomputable section

/-- Conditional expectation along `p` supplies the density of the pushforward, including when
the map identifies several atoms or several tuples of the original product. -/
theorem push_finite_density {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {g : Ω → ℂ} (hg : Integrable g μ) {p : Ω → ℝ} (hp : Measurable p)
    {S : Set ℝ} (hS : MeasurableSet S) (hSμ : μ (p ⁻¹' Sᶜ) = 0) :
    ∃ G : ℝ → ℂ, Integrable G (μ.map p) ∧ (μ.map p) Sᶜ = 0 ∧
      (∫ y, ‖G y‖ ∂μ.map p) ≤ ∫ a, ‖g a‖ ∂μ ∧
      ∀ f : ℝ → ℂ, Measurable f → (∀ y, ‖f y‖ ≤ 1) →
        (∫ y, G y * f y ∂μ.map p) = ∫ a, g a * f (p a) ∂μ := by
  let m : MeasurableSpace Ω := MeasurableSpace.comap p inferInstance
  let : MeasurableSpace Ω := mΩ
  have hm : m ≤ mΩ := hp.comap_le
  have hp' : Measurable[m] p := Measurable.of_comap_le le_rfl
  have hE : StronglyMeasurable[m] (μ[g | m]) := stronglyMeasurable_condExp
  obtain ⟨G, hG, hEq⟩ := hE.exists_eq_measurable_comp
  have hGi : Integrable G (μ.map p) := by
    apply (integrable_map_measure hG.aestronglyMeasurable hp.aemeasurable).mpr
    rw [← hEq]
    exact integrable_condExp
  refine ⟨G, hGi, by rw [Measure.map_apply hp hS.compl, hSμ], ?_, fun f hf hb => ?_⟩
  · calc
      (∫ y, ‖G y‖ ∂μ.map p) = ∫ a, ‖G (p a)‖ ∂μ := integral_map hp.aemeasurable hG.norm.aestronglyMeasurable
      _ = ∫ a, ‖μ[g | m] a‖ ∂μ := by rw [hEq]; rfl
      _ ≤ ∫ a, ‖g a‖ ∂μ := integral_norm_condExp_le g
  · have hfm : StronglyMeasurable[m] (fun a => f (p a)) := (hf.comp hp').stronglyMeasurable
    have hpull := condExp_stronglyMeasurable_bilin_of_bound (ContinuousLinearMap.mul ℝ ℂ) hm
      hfm hg 1 (Filter.Eventually.of_forall fun a => hb (p a))
    calc
      (∫ y, G y * f y ∂μ.map p) = ∫ a, G (p a) * f (p a) ∂μ :=
        integral_map hp.aemeasurable (hG.measurable.mul hf).aestronglyMeasurable
      _ = ∫ a, f (p a) * μ[g | m] a ∂μ := by rw [hEq]; simp only [Function.comp_apply, mul_comm]
      _ = ∫ a, (μ[fun a => f (p a) * g a | m]) a ∂μ := integral_congr_ae hpull.symm
      _ = ∫ a, g a * f (p a) ∂μ := by rw [integral_condExp hm]; simp only [mul_comm]

end

end Goldbach.DoubleSieve5LocalFourier

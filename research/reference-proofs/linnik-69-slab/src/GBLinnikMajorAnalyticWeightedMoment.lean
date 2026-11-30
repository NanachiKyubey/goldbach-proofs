import GBLinnikMajorAnalyticWeightedBounded
import GBLinnikMajorAnalyticWindowMoment

open MeasureTheory Finset Set
namespace GBLinnikMajorAnalyticWeightedMoment
open GBLinnikMajorAnalyticWindowPacket GBLinnikMajorAnalyticWindow
  GBLinnikMajorAnalyticAmplitude GBLinnikMajorAnalyticWindowMoment

/-- The right-endpoint form for an exponentially growing derivative moment. -/
theorem unit_window_two_moments_right {ι : Type*} (s : Finset ι) (ε : ℝ) (hε : |ε| ≤ 1)
    (freq : ι → ℝ) (c : ι → ℂ) {a : ℝ} (ha : 1 ≤ a) (B : ι → ℝ) (M₀ M₁ : ℝ)
    (hM₁ : 0 ≤ M₁)
    (hB : ∀ i ∈ s, (∑ j ∈ s, 4/(4+(freq i-freq j)^2)) ≤ B i)
    (h₀ : (∑ i ∈ s, B i * ‖c i * amp ε (freq i) a‖^2) ≤ M₀)
    (h₁ : ∀ t ∈ Ioc a (a+1),
       (∑ i ∈ s, B i * ‖c i * ampD ε (freq i) t‖^2) ≤ M₁*Real.exp (t-(a+1))) :
    let μ := (volume : Measure ℝ).restrict (Ioc a (a+1))
    l2 μ (fun x => ‖packet s ε freq c x x‖) ≤
      Real.sqrt (Real.exp 1 * M₀) +
      Real.sqrt (Real.exp 1 * M₁) * (2*(1-Real.exp (-(1:ℝ)/2))) := by
  intro μ
  have hw := GBLinnikMajorAnalyticWeightedBounded.unit_window_clean s ε hε freq c ha B hB
  apply hw.trans
  apply add_le_add
  · apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left h₀ (by positivity)
  · let U := fun t => Real.sqrt (Real.exp 1 * (∑ i ∈ s, B i * ‖c i * ampD ε (freq i) t‖^2))
    let K := Real.sqrt (Real.exp 1 * M₁)
    let V (t : ℝ) := K * Real.exp ((t-(a+1))/2)
    have hV : Integrable V μ := ((by unfold V; fun_prop : Continuous V).intervalIntegrable a (a+1)).1
    have hUmeas : Measurable U := by
      have hc : Continuous GBLinnikMajorAnalyticLogAngle.theta := by
        unfold GBLinnikMajorAnalyticLogAngle.theta; fun_prop
      have hs : Measurable GBLinnikMajorAnalyticAmplitude.slope := by
        unfold GBLinnikMajorAnalyticAmplitude.slope; fun_prop
      unfold U
      apply Measurable.sqrt
      apply Measurable.const_mul
      apply Finset.measurable_sum
      intro i _
      have hA : Measurable (fun t : ℝ => c i * ampD ε (freq i) t) := by
        unfold ampD amp
        fun_prop
      exact (hA.norm.pow_const 2).const_mul (B i)
    have hUV : ∀ᵐ t ∂μ, U t ≤ V t := by
      have hmem : ∀ᵐ t ∂μ, t ∈ Ioc a (a+1) := ae_restrict_mem measurableSet_Ioc
      filter_upwards [hmem] with t ht
      unfold U V K
      have hfac :
        Real.sqrt (Real.exp 1*(M₁*Real.exp (t-(a+1)))) =
          Real.sqrt (Real.exp 1*M₁)*Real.exp ((t-(a+1))/2) := by
        rw [← mul_assoc, Real.sqrt_mul (by positivity)]
        have hE : Real.exp (t-(a+1)) = (Real.exp ((t-(a+1))/2))^2 := by
          rw [pow_two, ← Real.exp_add]
          congr 1
          ring
        rw [hE, Real.sqrt_sq (Real.exp_pos _).le]
      rw [← hfac]
      apply Real.sqrt_le_sqrt
      exact mul_le_mul_of_nonneg_left (h₁ t ht) (by positivity)
    have hUI : Integrable U μ := hV.mono' hUmeas.aestronglyMeasurable <| hUV.mono fun t ht => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact ht
    calc
      _ ≤ ∫ t, V t ∂μ := integral_mono_ae hUI hV hUV
      _ = _ := by unfold V K; rw [integral_const_mul]; congr 1; exact integrate_half_growth a

end GBLinnikMajorAnalyticWeightedMoment
#print axioms GBLinnikMajorAnalyticWeightedMoment.unit_window_two_moments_right

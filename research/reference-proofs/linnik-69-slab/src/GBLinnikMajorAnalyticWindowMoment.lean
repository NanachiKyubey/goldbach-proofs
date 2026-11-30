import GBLinnikMajorAnalyticWeightedCount

open MeasureTheory Set Finset
namespace GBLinnikMajorAnalyticWindowMoment
open GBLinnikMajorAnalyticWindowBounded GBLinnikMajorAnalyticWindow
  GBLinnikMajorAnalyticWindowPacket GBLinnikMajorAnalyticAmplitude

theorem integrate_half_decay (a : ℝ) :
    (∫ t in Ioc a (a+1), Real.exp (-(t-a)/2)) =
      2*(1-Real.exp (-(1:ℝ)/2)) := by
  rw [← intervalIntegral.integral_of_le (by linarith : a ≤ a+1)]
  let f (x : ℝ) := Real.exp (-(x-a)/2)
  have hshift := intervalIntegral.integral_comp_add_right f
    (a:=0) (b:=1) a
  have he (x : ℝ) : f (x+a) = Real.exp (-(1:ℝ)/2*x) := by
    unfold f
    congr 1
    ring
  rw [zero_add,add_comm 1 a] at hshift
  simp_rw [he] at hshift
  change (∫ t in a..a+1, f t) = _
  rw [← hshift]
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => -2 * Real.exp (-(1:ℝ)/2*t))
      (Real.exp (-(1:ℝ)/2*x)) x := by
    convert (((hasDerivAt_id x).const_mul (-(1:ℝ)/2)).exp.const_mul (-2)) using 1
    · rfl
    change Real.exp (-(1:ℝ)/2*x) = -2 * (Real.exp (-(1:ℝ)/2*x) * (-(1:ℝ)/2 * 1))
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((by fun_prop : Continuous (fun x : ℝ => Real.exp (-(1:ℝ)/2*x))).intervalIntegrable 0 1)]
  norm_num
  ring

/-- Reduces the exact unit-window L² bound to just the two finite coefficient
moments in the stroke of the Bochner estimate. The exponential derivative envelope
integrates to 2(1−e^(−1/2)), with no extra constant. -/
theorem unit_window_two_moments {ι : Type*} (s : Finset ι) (ε : ℝ) (hε : |ε| ≤ 1)
    (freq : ι → ℝ) (c : ι → ℂ) {a : ℝ} (ha : 1 ≤ a) (B M₀ M₁ : ℝ)
    (hB₀ : 0 ≤ B) (hM₁ : 0 ≤ M₁)
    (hB : ∀ i ∈ s, (∑ j ∈ s, 4/(4+(freq i-freq j)^2)) ≤ B)
    (h₀ : (∑ i ∈ s, ‖c i * amp ε (freq i) a‖^2) ≤ M₀)
    (h₁ : ∀ t ∈ Ioc a (a+1),
       (∑ i ∈ s, ‖c i * ampD ε (freq i) t‖^2) ≤ M₁*Real.exp (-(t-a))) :
    let μ := (volume : Measure ℝ).restrict (Ioc a (a+1))
    l2 μ (fun x => ‖packet s ε freq c x x‖) ≤
      Real.sqrt (Real.exp 1 * (B * M₀)) +
      Real.sqrt (Real.exp 1 * (B * M₁)) * (2*(1-Real.exp (-(1:ℝ)/2))) := by
  intro μ
  have hw := unit_window_clean s ε hε freq c ha B hB
  apply hw.trans
  apply add_le_add
  · apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₀ hB₀) (by positivity)
  · let U := fun t => Real.sqrt (Real.exp 1 * (B * ∑ i ∈ s, ‖c i * ampD ε (freq i) t‖^2))
    let K := Real.sqrt (Real.exp 1 * (B * M₁))
    let V (t : ℝ) := K * Real.exp (-(t-a)/2)
    have hV : Integrable V μ := ((by unfold V; fun_prop : Continuous V).intervalIntegrable a (a+1)).1
    have hUmeas : Measurable U := by
      have hc : Continuous GBLinnikMajorAnalyticLogAngle.theta := by
        unfold GBLinnikMajorAnalyticLogAngle.theta; fun_prop
      have hs : Measurable GBLinnikMajorAnalyticAmplitude.slope := by
        unfold GBLinnikMajorAnalyticAmplitude.slope; fun_prop
      unfold U
      apply Measurable.sqrt
      apply Measurable.const_mul
      apply Measurable.const_mul
      apply Finset.measurable_sum
      intro i _
      unfold ampD amp
      fun_prop
    have hUV : ∀ᵐ t ∂μ, U t ≤ V t := by
      have hmem : ∀ᵐ t ∂μ, t ∈ Ioc a (a+1) := ae_restrict_mem measurableSet_Ioc
      filter_upwards [hmem] with t ht
      unfold U V K
      have hfac :
        Real.sqrt (Real.exp 1*(B*(M₁*Real.exp (-(t-a))))) =
          Real.sqrt (Real.exp 1*(B*M₁))*Real.exp (-(t-a)/2) := by
        rw [← mul_assoc B M₁, ← mul_assoc, Real.sqrt_mul (by positivity)]
        have hE : Real.exp (-(t-a)) = (Real.exp (-(t-a)/2))^2 := by
          rw [pow_two, ← Real.exp_add]
          congr 1
          ring
        rw [hE, Real.sqrt_sq (Real.exp_pos _).le]
      rw [← hfac]
      apply Real.sqrt_le_sqrt
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h₁ t ht) hB₀) (by positivity)
    have hUI : Integrable U μ := hV.mono' hUmeas.aestronglyMeasurable <| hUV.mono fun t ht => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact ht
    calc
      _ ≤ ∫ t, V t ∂μ := integral_mono_ae hUI hV hUV
      _ = _ := by unfold V K; rw [integral_const_mul]; congr 1; exact integrate_half_decay a

theorem integrate_half_growth (a : ℝ) :
    (∫ t in Ioc a (a+1), Real.exp ((t-(a+1))/2)) =
      2*(1-Real.exp (-(1:ℝ)/2)) := by
  rw [← intervalIntegral.integral_of_le (by linarith : a ≤ a+1)]
  let f (x : ℝ) := Real.exp ((x-(a+1))/2)
  have hshift := intervalIntegral.integral_comp_add_right f
    (a:=0) (b:=1) a
  have he (x : ℝ) : f (x+a) = Real.exp ((x-1)/2) := by
    unfold f
    congr 1
    ring
  rw [zero_add,add_comm 1 a] at hshift
  simp_rw [he] at hshift
  change (∫ t in a..a+1, f t) = _
  rw [← hshift]
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => 2 * Real.exp ((t-1)/2))
      (Real.exp ((x-1)/2)) x := by
    convert (((hasDerivAt_id x).sub_const 1).div_const 2).exp.const_mul 2 using 1
    · rfl
    change Real.exp ((x-1)/2) = 2 * (Real.exp ((x-1)/2) * (1/2))
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((by fun_prop : Continuous (fun x : ℝ => Real.exp ((x-1)/2))).intervalIntegrable 0 1)]
  norm_num
  ring

/-- The right-endpoint form for an exponentially growing derivative moment. -/
theorem unit_window_two_moments_right {ι : Type*} (s : Finset ι) (ε : ℝ) (hε : |ε| ≤ 1)
    (freq : ι → ℝ) (c : ι → ℂ) {a : ℝ} (ha : 1 ≤ a) (B M₀ M₁ : ℝ)
    (hB₀ : 0 ≤ B) (hM₁ : 0 ≤ M₁)
    (hB : ∀ i ∈ s, (∑ j ∈ s, 4/(4+(freq i-freq j)^2)) ≤ B)
    (h₀ : (∑ i ∈ s, ‖c i * amp ε (freq i) a‖^2) ≤ M₀)
    (h₁ : ∀ t ∈ Ioc a (a+1),
       (∑ i ∈ s, ‖c i * ampD ε (freq i) t‖^2) ≤ M₁*Real.exp (t-(a+1))) :
    let μ := (volume : Measure ℝ).restrict (Ioc a (a+1))
    l2 μ (fun x => ‖packet s ε freq c x x‖) ≤
      Real.sqrt (Real.exp 1 * (B * M₀)) +
      Real.sqrt (Real.exp 1 * (B * M₁)) * (2*(1-Real.exp (-(1:ℝ)/2))) := by
  intro μ
  have hw := unit_window_clean s ε hε freq c ha B hB
  apply hw.trans
  apply add_le_add
  · apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₀ hB₀) (by positivity)
  · let U := fun t => Real.sqrt (Real.exp 1 * (B * ∑ i ∈ s, ‖c i * ampD ε (freq i) t‖^2))
    let K := Real.sqrt (Real.exp 1 * (B * M₁))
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
      apply Measurable.const_mul
      apply Finset.measurable_sum
      intro i _
      unfold ampD amp
      fun_prop
    have hUV : ∀ᵐ t ∂μ, U t ≤ V t := by
      have hmem : ∀ᵐ t ∂μ, t ∈ Ioc a (a+1) := ae_restrict_mem measurableSet_Ioc
      filter_upwards [hmem] with t ht
      unfold U V K
      have hfac :
        Real.sqrt (Real.exp 1*(B*(M₁*Real.exp (t-(a+1))))) =
          Real.sqrt (Real.exp 1*(B*M₁))*Real.exp ((t-(a+1))/2) := by
        rw [← mul_assoc B M₁, ← mul_assoc, Real.sqrt_mul (by positivity)]
        have hE : Real.exp (t-(a+1)) = (Real.exp ((t-(a+1))/2))^2 := by
          rw [pow_two, ← Real.exp_add]
          congr 1
          ring
        rw [hE, Real.sqrt_sq (Real.exp_pos _).le]
      rw [← hfac]
      apply Real.sqrt_le_sqrt
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h₁ t ht) hB₀) (by positivity)
    have hUI : Integrable U μ := hV.mono' hUmeas.aestronglyMeasurable <| hUV.mono fun t ht => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact ht
    calc
      _ ≤ ∫ t, V t ∂μ := integral_mono_ae hUI hV hUV
      _ = _ := by unfold V K; rw [integral_const_mul]; congr 1; exact integrate_half_growth a

end GBLinnikMajorAnalyticWindowMoment

#print axioms GBLinnikMajorAnalyticWindowMoment.unit_window_two_moments

#print axioms GBLinnikMajorAnalyticWindowMoment.unit_window_two_moments_right

import GBLinnikMajorAnalyticWindow

open MeasureTheory Finset Set
namespace GBLinnikMajorAnalyticAmplitude
open GBLinnikMajorAnalyticLogAngle GBLinnikMajorAnalyticCriticalGamma

noncomputable def slope (v : ℝ) : ℝ :=
  Real.exp (-v) / Real.sqrt (1-(Real.exp (-v))^2)

noncomputable def amp (ε γ v : ℝ) : ℂ :=
  Complex.Gamma (rho γ) * ((Real.exp (ε * γ * theta v) : ℝ) : ℂ)

noncomputable def ampD (ε γ v : ℝ) : ℂ := amp ε γ v * ((ε*γ*slope v : ℝ) : ℂ)

theorem amp_diff (ε γ : ℝ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (amp ε γ) (ampD ε γ v) v := by
  have h := ((theta_deriv hv).const_mul (ε*γ)).exp.ofReal_comp
  have hh := h.const_mul (Complex.Gamma (rho γ))
  unfold ampD amp slope
  convert hh using 1
  push_cast
  ring

theorem amp_diff_bound {ε γ v : ℝ} (hε : |ε| ≤ 1) (hv : 1 ≤ v) :
    ‖ampD ε γ v‖ ≤ ‖amp ε γ v‖ * ((269/250:ℝ)*Real.exp (-v)*|γ|) := by
  have hSlope : 0 ≤ slope v := by unfold slope; positivity
  have hs : slope v ≤ (269/250:ℝ)*Real.exp (-v) := by
    simpa only [slope,(theta_deriv (by linarith : 0 < v)).deriv] using theta_deriv_le hv
  unfold ampD
  rw [norm_mul, Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg hSlope]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    |ε| * |γ| *slope v ≤ 1 * |γ| *slope v :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hε (abs_nonneg _)) hSlope
    _ ≤ _ := by
      rw [one_mul,mul_comm |γ|]
      exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)

theorem packet_ftc {ι : Type*} (s : Finset ι) (ε : ℝ) (freq : ι → ℝ) (c : ι → ℂ)
    {a x : ℝ} (ha : 1 ≤ a) (hx : a ≤ x) :
    (∑ i ∈ s, c i * amp ε (freq i) x * Complex.exp (-((freq i*x:ℝ):ℂ)*Complex.I)) =
      (∑ i ∈ s, c i * amp ε (freq i) a * Complex.exp (-((freq i*x:ℝ):ℂ)*Complex.I)) +
      ∫ u in a..x, ∑ i ∈ s, c i * ampD ε (freq i) u *
        Complex.exp (-((freq i*x:ℝ):ℂ)*Complex.I) := by
  let f (u : ℝ) := ∑ i ∈ s, c i * amp ε (freq i) u * Complex.exp (-((freq i*x:ℝ):ℂ)*Complex.I)
  let d (u : ℝ) := ∑ i ∈ s, c i * ampD ε (freq i) u * Complex.exp (-((freq i*x:ℝ):ℂ)*Complex.I)
  have hd (u : ℝ) (hu : u ∈ uIcc a x) : HasDerivAt f (d u) u := by
    have hpos : 0 < u := by
      rw [uIcc_of_le hx] at hu
      have := (Set.mem_Icc.mp hu).1
      linarith
    exact HasDerivAt.fun_sum (fun i _ => ((amp_diff ε (freq i) hpos).const_mul _).mul_const _)
  have hcnt : ContinuousOn d (uIcc a x) := by
    rw [uIcc_of_le hx]
    have hc : Continuous theta := by unfold theta; fun_prop
    have hs : ContinuousOn slope (Icc a x) := by
      unfold slope
      apply ContinuousOn.div (by fun_prop) (by fun_prop)
      intro u hu
      have hu' : 0 < u := by have := (Set.mem_Icc.mp hu).1; linarith
      have he := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hu')
      have hE := Real.exp_pos (-u)
      exact (Real.sqrt_pos.2 (by nlinarith)).ne'
    apply continuousOn_finsetSum
    intro i _
    unfold ampD amp
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcnt.intervalIntegrable)
  change f x = f a + ∫ u in a..x, d u
  rw [h]
  abel

end GBLinnikMajorAnalyticAmplitude

#print axioms GBLinnikMajorAnalyticAmplitude.amp_diff_bound
#print axioms GBLinnikMajorAnalyticAmplitude.packet_ftc

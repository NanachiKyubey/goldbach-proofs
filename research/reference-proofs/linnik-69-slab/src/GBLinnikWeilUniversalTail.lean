import GBLinnikWeilCentralGrid
import GBLinnikWeilOptimizer

open Set MeasureTheory
namespace GBLinnikWeilUniversalTail
open GBLinnikWeilCentralGrid GBLinnikWeilJointShape GBLinnikWeilEndpoint
open GBLinnikWeilOptimizer GBLinnikWeilExponentialTail
open GBLinnikWeilTailMassNumerical GBLinnikMinorWeilCos

theorem maximizer {U : ℝ} (hU : 0 ≤ U) (T : ℝ) :
    ∃ v ∈ Icc 0 U, maxJoint U T = joint T v := by
  obtain ⟨v,hv,h⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hU)
    (joint_cont T).continuousOn
  refine ⟨v,hv, IsGreatest.csSup_eq ⟨⟨v,hv,rfl⟩,?_⟩⟩
  rintro _ ⟨u,hu,rfl⟩
  exact h hu

theorem optimizer_symmetric_pair {U T x v : ℝ} (hv : 0 ≤ v) (hvU : v ≤ U)
    (hx : 0 ≤ x) (hsep : 1 ≤ T-x) (he : maxJoint U T = joint T v) :
    (2*Real.cosh ((Real.pi/2-Real.arctan v)*x)/1.001)*maxJoint U T ≤
      maxJoint U (T+x)+maxJoint U (T-x) := by
  rw [he]
  refine le_trans ?_ (add_le_add (joint_le_maxJoint hv hvU) (joint_le_maxJoint hv hvU))
  simp_rw [joint_eq_shape_envelope]
  have hd : 0 ≤ Real.pi/2-Real.arctan v := sub_nonneg.mpr (Real.arctan_lt_pi_div_two v).le
  have ha := Real.arctan_nonneg.mpr hv
  have hd' : Real.pi/2-Real.arctan v ≤ Real.pi-(Real.pi/2-Real.arctan v) := by linarith
  have h := symmetric_pair_lower hd hd' hx hsep
  have h' := mul_le_mul_of_nonneg_left h (show 0≤shape v by unfold shape; positivity)
  linarith only [h']

theorem universal_tail_conv_mass {U T : ℝ} (hU : 0 ≤ U) (hT : 31/10 ≤ T) :
    (978/1000:ℝ)*G U T ≤ conv U T := by
  let S := 3*Real.pi/(V:ℝ)
  obtain ⟨v,hv,he⟩ := maximizer hU T
  let δ := Real.pi/2-Real.arctan v
  let B := maxJoint U T
  have hT₀ : 0 ≤ T := by linarith
  have hS : 0 ≤ S := by dsimp [S]; exact div_nonneg (by positivity) (by norm_num [V])
  have hS₃ : S ≤ 21/10 := by
    dsimp [S,V]
    norm_num
    have h := piH
    norm_num [GBLinnikWeilAtanCertificate.piHi] at h
    linarith
  have hB : 0 ≤ B := by
    simpa only [B,G,abs_of_nonneg hT₀] using G_nonneg hU T
  have hI := integ_product hU (f:=fun x => T-x) (measurable_const.sub measurable_id)
  have hI' := integ_product hU (f:=fun x => T+x) (measurable_const.add measurable_id)
  have hCos : IntervalIntegrable (fun x => W x*Real.cosh (δ*x)) volume 0 S :=
    integ_hat.intervalIntegrable.mul_continuousOn
      (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).continuousOn
  have hPair : IntervalIntegrable (fun x => W x*(G U (T-x)+G U (T+x))) volume 0 S := by
    simpa only [mul_add] using (hI.intervalIntegrable.add hI'.intervalIntegrable
      : IntervalIntegrable _ volume 0 S)
  have hLower := intervalIntegral.integral_mono_on hS
    (hCos.const_mul (2*B/1.001)) hPair (fun x hx => by
      have hsep : 1 ≤ T-x := by linarith only [hx.2,hS₃,hT]
      have hp := optimizer_symmetric_pair hv.1 hv.2 hx.1 hsep he
      have hh := mul_le_mul_of_nonneg_left hp (nonneg_hat x)
      change W x * _ ≤ W x * _ at hh
      have hxA : 0 ≤ T-x := by linarith
      have hxB : 0 ≤ T+x := add_nonneg hT₀ hx.1
      simp only [G,abs_of_nonneg hxA,abs_of_nonneg hxB]
      dsimp [B,δ]
      linarith only [show (2*maxJoint U T/1.001) * (W x * Real.cosh ((Real.pi/2-Real.arctan v)*x)) ≤
            W x * (maxJoint U (T+x)+maxJoint U (T-x)) by
        convert hh using 1; ring])
  rw [intervalIntegral.integral_const_mul] at hLower
  have hh := cosh_tail_mass δ
  have hm := (le_div_iff₀ (by positivity : 0 < Real.pi*(1001/1000))).1 hh
  have hm' := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2*B/1.001 by positivity)
  have h := hm'.trans (hLower.trans (paired_prefix_le hU hS T))
  unfold G conv
  rw [abs_of_nonneg hT₀]
  apply (le_div_iff₀ (by positivity)).2
  dsimp [B] at h
  convert h using 1; ring

theorem global_from_short_band {U c α : ℝ} (hU : 0 ≤ U) (hc : 0 ≤ c)
    (hα : 0 ≤ α) (hαtail : 1 ≤ α*(978/1000))
    (hbounded : ∀ T ∈ Icc (0:ℝ) (31/10), G U T ≤ c*W T+α*conv U T) :
    ∀ T : ℝ, G U T ≤ c*W T+α*conv U T := by
  have hb (T : ℝ) (hT : 0 ≤ T) : G U T ≤ c*W T+α*conv U T := by
    by_cases h : T ≤ 31/10
    · exact hbounded T ⟨hT,h⟩
    have htail := mul_le_mul_of_nonneg_left (universal_tail_conv_mass hU (le_of_not_ge h)) hα
    have hg : G U T ≤ α*((978/1000)*G U T) := by
      rw [← mul_assoc]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hαtail (G_nonneg hU T)
    have hw : 0 ≤ c*W T := mul_nonneg hc (nonneg_hat T)
    linarith only [htail,hg,hw]
  intro t
  by_cases ht : 0 ≤ t
  · exact hb t ht
  · have h := hb (-t) (neg_nonneg.mpr (le_of_not_ge ht))
    simpa only [G_even,W_even,conv_even] using h

#print axioms universal_tail_conv_mass
#print axioms global_from_short_band
end GBLinnikWeilUniversalTail

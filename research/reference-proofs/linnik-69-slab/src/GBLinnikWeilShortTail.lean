import GBLinnikWeilUniversalTail
import GBLinnikWeilPointData

open Set MeasureTheory
namespace GBLinnikWeilShortTail
open GBLinnikWeilCentralGrid GBLinnikWeilJointShape GBLinnikWeilEndpoint
open GBLinnikWeilOptimizer GBLinnikWeilExponentialTail GBLinnikWeilUniversalTail
open GBLinnikWeilTailMassNumerical GBLinnikMinorWeilCos

theorem den_anti : Antitone den := by
  intro a b hab
  unfold den
  apply Real.sqrt_le_sqrt
  apply add_le_add le_rfl
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left hab (by linarith [Real.pi_pos])

theorem improving_symmetric_pair {U T x v M : ℝ} (hv : 0 ≤ v) (hvU : v ≤ U)
    (hx : 0 ≤ x) (hd : den (T-x) ≤ M) (he : maxJoint U T = joint T v) :
    (2/M)*maxJoint U T ≤ maxJoint U (T+x)+maxJoint U (T-x) := by
  let d := Real.pi/2-Real.arctan v
  have hM : 0 < M := ((by norm_num : (0:ℝ)<1).trans_le (den_lower _)).trans_le hd
  have dpos (t : ℝ) : 0 < den t := (by norm_num : (0:ℝ)<1).trans_le (den_lower t)
  have hf (t : ℝ) (ht : T-x≤t) : num d t/M ≤ envelope d t :=
    div_le_div_of_nonneg_left (num_pos _ _).le (dpos _) ((den_anti ht).trans hd)
  have hn : 2*num d T ≤ num d (T+x)+num d (T-x) := by
    unfold num
    rw [add_add_add_comm,exp_pair,exp_pair]
    have ha := mul_le_mul_of_nonneg_right (Real.one_le_cosh (d*x))
      (Real.exp_nonneg (-d*T))
    have hb := mul_le_mul_of_nonneg_right (Real.one_le_cosh ((Real.pi-d)*x))
      (Real.exp_nonneg (-(Real.pi-d)*T))
    nlinarith only [ha,hb]
  have hE : (2/M)*envelope d T ≤ envelope d (T+x)+envelope d (T-x) := by
    calc
      _ ≤ (2/M)*num d T := mul_le_mul_of_nonneg_left
        (div_le_self (num_pos _ _).le (den_lower _)) (by positivity)
      _ = (2*num d T)/M := by ring
      _ ≤ (num d (T+x)+num d (T-x))/M := div_le_div_of_nonneg_right hn hM.le
      _ ≤ _ := by rw [add_div]; exact add_le_add (hf _ (by linarith)) (hf _ le_rfl)
  rw [he]
  refine le_trans ?_ (add_le_add (joint_le_maxJoint hv hvU) (joint_le_maxJoint hv hvU))
  simp only [joint_eq_shape_envelope]
  change (2/M)*(shape v*envelope d T) ≤ shape v*envelope d (T+x)+shape v*envelope d (T-x)
  have h' := mul_le_mul_of_nonneg_left hE (show 0 ≤ shape v by unfold shape; positivity)
  linarith only [h']

theorem conv_lower_kernel {U T S : ℝ} (hU : 0 ≤ U) (hS : 0 ≤ S) (hST : S ≤ T)
    (h : (978/1000:ℝ)*Real.pi ≤ ∫ x in (0:ℝ)..S, W x / den (S-x)) :
    (978/1000:ℝ)*G U T ≤ conv U T := by
  obtain ⟨v,hv,he⟩ := maximizer hU T
  have hT₀ := hS.trans hST
  have hB : 0 ≤ maxJoint U T := by simpa only [G,abs_of_nonneg hT₀] using G_nonneg hU T
  have hD : Continuous (fun x : ℝ => (den (S-x))⁻¹) := by
    unfold den
    fun_prop (disch := intro r; positivity)
  have hF : IntervalIntegrable (fun x => W x / den (S-x)) volume 0 S := by
    simpa only [W,div_eq_mul_inv] using
      integ_hat.intervalIntegrable.mul_continuousOn hD.continuousOn
  have hI := integ_product hU (f:=fun x => T-x) (measurable_const.sub measurable_id)
  have hI' := integ_product hU (f:=fun x => T+x) (measurable_const.add measurable_id)
  have hPair : IntervalIntegrable (fun x => W x*(G U (T-x)+G U (T+x))) volume 0 S := by
    simpa only [mul_add] using (hI.intervalIntegrable.add hI'.intervalIntegrable :
      IntervalIntegrable _ volume 0 S)
  have hLower := intervalIntegral.integral_mono_on hS
    (hF.const_mul (2*maxJoint U T)) hPair (fun x hx => by
      have hden := den_anti (show S-x ≤ T-x by linarith)
      have hp := improving_symmetric_pair hv.1 hv.2 hx.1 hden he
      have hh := mul_le_mul_of_nonneg_left hp (nonneg_hat x)
      change W x * _ ≤ W x * _ at hh
      have hxA : 0 ≤ T-x := by linarith only [hx.2,hST]
      have hxB : 0 ≤ T+x := add_nonneg hT₀ hx.1
      simp only [G,abs_of_nonneg hxA,abs_of_nonneg hxB]
      calc
        _ = W x * ((2/den (S-x))*maxJoint U T) := by ring
        _ ≤ _ := by simpa only [add_comm (maxJoint U (T+x))] using hh)
  rw [intervalIntegral.integral_const_mul] at hLower
  have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*maxJoint U T by positivity)
  have h' := hm.trans (hLower.trans (paired_prefix_le hU hS T))
  unfold G conv
  rw [abs_of_nonneg hT₀]
  apply (le_div_iff₀ (by positivity)).2
  convert h' using 1; ring

#print axioms conv_lower_kernel
end GBLinnikWeilShortTail

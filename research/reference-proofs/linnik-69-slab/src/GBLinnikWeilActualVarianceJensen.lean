import GBLinnikWeilActualVarianceMoment
import GBLinnikWeilPrimePenaltyNumerical

open MeasureTheory Set
open scoped FourierTransform
namespace GBLinnikWeilActualArchimedean
open Real GBLinnikMinorWeilCos GBLinnikWeilActualDecay GBLinnikWeilPrimePenaltyBound
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticCompletedZeros.Primitive
open GBLinnikMajorAnalyticGlobalRow GBLinnikMajorAnalyticHadamardInputs
noncomputable section

theorem eta_even (V t : ℝ) : η V 0 (-t) = η V 0 t := by
  unfold η weilHatWidth weilHat pulseHat
  simp [mul_neg,cos_neg]

theorem eta_first_moment (V : ℝ) : (∫ t, t*η V 0 t) = 0 := by
  have hm : MeasurableEmbedding (fun x : ℝ => -x) :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp hm
    (fun t : ℝ => t*η V 0 t)
  simp only [eta_even,neg_mul,integral_neg] at h
  linarith

theorem eta_log_moment (V τ : ℝ) (hv : 0 < V) :
    (∫ t, η V τ t*L t) ≤ Real.log (τ^2+(π/V)^2+9/4)/2 := by
  let m := τ^2+(π/V)^2+9/4
  have hm : 0 < m := by unfold m; positivity
  let d := η V τ
  have hI : Integrable d := eta_integrable V τ hv
  have he (t : ℝ) : d t = η V 0 (t-τ) := by unfold d η; rw [sub_zero]
  have h1 : Integrable (fun t => (t-τ)*d t) := by
    simp_rw [he]
    simpa only [pow_one] using (eta_moment_integrable V hv 1 (by decide)).comp_sub_right τ
  have h2 : Integrable (fun t => (t-τ)^2*d t) := by
    simp_rw [he]
    exact (eta_moment_integrable V hv 2 (by decide)).comp_sub_right τ
  have hJ1 : (∫ t, (t-τ)*d t) = 0 := by
    simp_rw [he]
    exact (integral_sub_right_eq_self (μ := volume) (fun t : ℝ => t*η V 0 t) τ).trans
      (eta_first_moment V)
  have hJ2 : (∫ t, (t-τ)^2*d t) = (π/V)^2 := by
    simp_rw [he]
    exact (integral_sub_right_eq_self (μ := volume) (fun t : ℝ => t^2*η V 0 t) τ).trans
      (eta_second_moment V hv)
  let a (t : ℝ) := t^2+9/4
  have hF : (fun t => a t*d t) =
      fun t => ((t-τ)^2*d t+(2*τ)*((t-τ)*d t))+(τ^2+9/4)*d t := by
    funext t
    unfold a
    ring
  have hsum : Integrable (fun t => (t-τ)^2*d t+(2*τ)*((t-τ)*d t)) := h2.add (h1.const_mul _)
  have hFd : Integrable (fun t => a t*d t) := by
    rw [hF]
    exact hsum.add (hI.const_mul _)
  have hMd : (∫ t, a t*d t) = m := by
    rw [hF,integral_add hsum (hI.const_mul _), integral_add h2 (h1.const_mul _),
      integral_const_mul,integral_const_mul,hJ1,hJ2,show (∫ t,d t)=1 from eta_mass V τ hv]
    unfold m
    ring
  have hf : Integrable (fun t => (1/(2*m))*(a t*d t)) := hFd.const_mul _
  have hh : Integrable (fun t => (Real.log m/2)*d t+(1/(2*m))*(a t*d t)) := (hI.const_mul _).add hf
  have hi : Integrable (fun t => (Real.log m/2)*d t+(1/(2*m))*(a t*d t)-(1/2)*d t) :=
    hh.sub (hI.const_mul _)
  have h := integral_mono (actual_log_integrable V τ hv) hi (fun t => by
    have ht : 0 < a t := by unfold a; positivity
    have h' := Real.log_le_sub_one_of_pos (div_pos ht hm)
    rw [Real.log_div ht.ne' hm.ne'] at h'
    have H := mul_le_mul_of_nonneg_right h' (eta_nonneg V τ t hv)
    change _ ≤ (Real.log m/2)*η V τ t+(1/(2*m))*(a t*η V τ t)-(1/2)*η V τ t
    unfold L
    unfold a at H ⊢
    have hh' : 1/(2*m) = (1/m)/2 := by rw [div_div,mul_comm m]
    rw [hh']
    simp only [div_eq_mul_inv] at H ⊢
    nlinarith only [H])
  rw [integral_sub hh (hI.const_mul _), integral_add (hI.const_mul _) hf, integral_const_mul,
    integral_const_mul,integral_const_mul, hMd, show (∫ t,d t)=1 from eta_mass V τ hv] at h
  have heq : (1/(2*m))*m = 1/2 := by field_simp [hm.ne']
  rw [heq] at h
  linarith only [h]

/-- Actual numerical prime penalty and exact Jensen normalization at the manuscript width. -/
theorem actual_script_rhs_9_2 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) (hGRH : rightNonvanishing)
    (u c Y Y₀ τ : ℝ) (hu : 0 < u) (hc : 0 < c) (hY : 1 < Y)
    (hY₀ : 0 < Y₀) (hYY : Y₀ ≤ Real.log Y) (hQY : (q:ℝ) ≤ u*c*Real.sqrt Y) :
    (∑' r : zeros χ, (analyticOrderNatAt χ.LFunction r.val : ℂ) *
      𝓕 (W (9/2)) ((r.val.im-τ)/(2*π))).re / Real.log Y ≤
        scriptRhs u c (9/2) 5.69300021 Y₀ τ := by
  have hP : P (9/2) ≤ 5.69300021 := by
    have h := GBLinnikWeilPrimePenaltyCheck.verified_prime_penalty
    norm_num [GBLinnikWeilPrimePenaltyCheck.V] at h ⊢
    exact h
  apply actual_script_rhs_of_moment χ hχ hp hGRH u c Y Y₀ (9/2) _ τ hu hc hY hY₀ hYY hQY
    (by norm_num) hP
  have h := eta_log_moment (9/2) τ (by norm_num)
  convert h using 1

#print axioms eta_log_moment
#print axioms actual_script_rhs_9_2
end
end GBLinnikWeilActualArchimedean

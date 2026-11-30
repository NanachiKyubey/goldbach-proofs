import GBLinnikMajorAnalyticComplexEuler
import Mathlib.MeasureTheory.Integral.Gamma

open MeasureTheory Set Filter
namespace GBLinnikMajorAnalyticQuarterMoments
noncomputable section

def W (b t : ℝ) := t^(-(1/4:ℝ))*Real.exp (-b*t)
def M (b : ℝ) := (1/b)^(3/4:ℝ)*Real.Gamma (3/4)

lemma W_integrable {b : ℝ} (hb : 0<b) : IntegrableOn (W b) (Set.Ioi 0) := by
  unfold W
  simpa only [Real.rpow_one] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (s:=-(1/4:ℝ)) (p:=1) (by norm_num) (by norm_num) hb)

lemma W_int {b : ℝ} (hb : 0<b) :
    (∫ t in Ioi (0:ℝ), W b t) = M b := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=3/4) (by norm_num) hb
  norm_num [W,M,neg_mul] at h ⊢
  exact h

lemma tW_eq (b : ℝ) {t : ℝ} (ht : 0<t) :
    t*W b t = t^(3/4:ℝ)*Real.exp (-b*t) := by
  unfold W
  rw [← mul_assoc,show t*t^(-(1/4:ℝ))=t^(3/4:ℝ) by
    calc
      _ = t^(1:ℝ)*t^(-(1/4:ℝ)) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add ht]; norm_num]

lemma tW_integrable {b : ℝ} (hb : 0<b) :
    IntegrableOn (fun t : ℝ => t*W b t) (Ioi 0) := by
  have h : IntegrableOn (fun t : ℝ => t^(3/4:ℝ)*Real.exp (-b*t)) (Ioi 0) := by
    simpa only [Real.rpow_one] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (s:=3/4) (p:=1) (by norm_num) (by norm_num) hb)
  exact h.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun _ ht => (tW_eq b ht).symm)

lemma tW_int {b : ℝ} (hb : 0<b) :
    (∫ t in Ioi (0:ℝ), t*W b t) = (3/(4*b))*M b := by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun _ ht => tW_eq b ht)]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=7/4) (by norm_num) hb
  rw [show (7/4:ℝ)-1=3/4 by norm_num] at h
  simp only [neg_mul] at *
  rw [h]
  unfold M
  rw [show (7/4:ℝ)=(3/4:ℝ)+1 by norm_num,Real.rpow_add (by positivity),Real.rpow_one,
    Real.Gamma_add_one (show (3/4:ℝ)≠0 by norm_num)]
  ring

/-- Integrate the logarithmic row weight against the exact quarter-Gamma
vertical envelope. The logarithm is tangent-majorized at its Gamma-weighted
mean, rather than replaced by a polynomial in ordinate. -/
theorem log_weight_int {b q : ℝ} (hb : 0<b) (hq : 1≤q) :
    let μ := (volume : Measure ℝ).restrict (Ioi 0)
    Integrable (fun t => W b t*Real.log (q*(t+4))) μ ∧
    (∫ t in Ioi (0:ℝ), W b t*Real.log (q*(t+4))) ≤
       M b*Real.log (q*(4+3/(4*b))) := by
  intro μ
  let m := 4+3/(4*b)
  have hm : 0<m := by unfold m; positivity
  have hq0 : 0<q := by linarith
  let F (t : ℝ) := (Real.log (q*m)+4/m-1)*W b t + (1/m)*(t*W b t)
  have hF : Integrable F μ := ((W_integrable hb).const_mul _).add ((tW_integrable hb).const_mul _)
  have hTan (t : ℝ) (ht : 0<t) :
      Real.log (q*(t+4)) ≤ Real.log (q*m)+(t+4)/m-1 := by
    have h := Real.log_le_sub_one_of_pos (show 0<(t+4)/m by positivity)
    rw [Real.log_div (by positivity) hm.ne'] at h
    rw [Real.log_mul hq0.ne' (by positivity),Real.log_mul hq0.ne' hm.ne']
    linarith
  have hPt (t : ℝ) (ht : 0<t) : W b t*Real.log (q*(t+4)) ≤ F t := by
    have h := mul_le_mul_of_nonneg_left (hTan t ht) (show 0≤W b t by unfold W; positivity)
    apply h.trans_eq
    unfold F
    ring
  have hc : ContinuousOn (fun t => W b t*Real.log (q*(t+4))) (Ioi 0) := by
    intro t ht
    have ht' : 0<t := ht
    have hW : ContinuousAt (W b) t := by unfold W; fun_prop (disch := positivity)
    have hLog : ContinuousAt (fun t : ℝ => Real.log (q*(t+4))) t := by
      exact (Real.continuousAt_log (by positivity : q*(t+4)≠0)).comp
        (f:=fun x : ℝ => q*(x+4)) (by fun_prop)
    exact (hW.mul hLog).continuousWithinAt
  have hI : Integrable (fun t => W b t*Real.log (q*(t+4))) μ := by
    apply hF.mono' (hc.aestronglyMeasurable measurableSet_Ioi)
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro t ht
    have ht' : 0<t := ht
    have hL : 0≤Real.log (q*(t+4)) := Real.log_nonneg
      (one_le_mul_of_one_le_of_one_le hq (by linarith))
    rw [Real.norm_of_nonneg (mul_nonneg (by unfold W; positivity) hL)]
    exact hPt t ht'
  refine ⟨hI, ?_⟩
  calc
    _ ≤ ∫ t in Ioi (0:ℝ), F t := setIntegral_mono_on hI hF measurableSet_Ioi hPt
    _ = _ := by
      unfold F
      rw [integral_add ((W_integrable hb).const_mul _) ((tW_integrable hb).const_mul _),
        integral_const_mul,integral_const_mul,W_int hb,tW_int hb]
      unfold m
      have hM : 4+3/(4*b)≠0 := by positivity
      field_simp
      ring

end
end GBLinnikMajorAnalyticQuarterMoments
#print axioms GBLinnikMajorAnalyticQuarterMoments.log_weight_int

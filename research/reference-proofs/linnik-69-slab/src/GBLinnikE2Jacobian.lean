import GBLinnikE2ActualCover
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

open MeasureTheory Real Set
noncomputable section
namespace GBLinnikE2Jacobian
open GBLinnikE2ActualCover GBLinnikE2Scalar

def invB (v : ℝ) : ℝ := √(exp (2*v)-1)
def jac (v : ℝ) : ℝ := (√(1-(exp (-v))^2))⁻¹

lemma invB_deriv {v : ℝ} (hv : 0 < v) :
    HasDerivAt invB (exp (2*v) / √(exp (2*v)-1)) v := by
  unfold invB
  have hp : 0 < exp (2*v)-1 := sub_pos.mpr (one_lt_exp_iff.mpr (by linarith))
  have hE : HasDerivAt (fun x : ℝ => exp (2*x)-1) (exp (2*v)*2) v := by
    simpa only [Function.comp_def, mul_comm (2:ℝ),one_mul] using
      (((hasDerivAt_exp (2*v)).comp v ((hasDerivAt_id v).const_mul 2)).sub_const 1)
  convert (Real.hasDerivAt_sqrt hp.ne').comp v hE using 1
  · rfl
  · field_simp [(Real.sqrt_pos.2 hp).ne']

lemma B_invB {v : ℝ} (hv : 0≤v) : B (invB v)=v := by
  unfold B invB
  have hp : 0≤exp (2*v)-1 := sub_nonneg.mpr (one_le_exp_iff.mpr (by positivity))
  rw [Real.sq_sqrt hp, show 1+(exp (2*v)-1)=exp (2*v) by ring, Real.log_exp]
  ring

lemma invB_B {x : ℝ} (hx : 0≤x) : invB (B x)=x := by
  unfold invB B
  rw [show 2*(log (1+x^2)/2)=log (1+x^2) by ring, Real.exp_log (by positivity),
    show 1+x^2-1=x^2 by ring, Real.sqrt_sq hx]

lemma jac_bound {v : ℝ} (hv : 1≤v) : 0≤jac v ∧ jac v≤1.076 := by
  have hd0 : 0≤exp (-v) := (exp_pos _).le
  have h1 : exp (-v) ≤ exp (-1) := exp_le_exp.mpr (by linarith)
  have h2 := pow_le_pow_left₀ hd0 h1 2
  have h3 : exp (-1)^2 = d := by rw [Real.exp_neg,inv_pow]; rfl
  rw [h3] at h2
  have h4 : 0<1-exp (-v)^2 := by linarith [h2,d_bounds.2]
  unfold jac
  refine ⟨by positivity, ?_⟩
  apply le_trans _ J_bounds.2
  unfold J
  apply (inv_le_inv₀ (Real.sqrt_pos.2 h4) (Real.sqrt_pos.2 (by linarith [d_bounds.2]))).2
  apply Real.sqrt_le_sqrt
  linarith

lemma jac_eq {v : ℝ} (hv : 0<v) :
    exp (-v)*(exp (2*v) / √(exp (2*v)-1)) = jac v := by
  have he : 0<1-(exp (-v))^2 := by
    have h := exp_lt_one_iff.mpr (neg_neg_of_pos hv)
    nlinarith [exp_pos (-v)]
  have hsq : exp (2*v)-1 = (exp v)^2*(1-(exp (-v))^2) := by
    rw [two_mul,exp_add,exp_neg]
    field_simp
  unfold jac
  rw [hsq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (exp_pos _).le, exp_neg, two_mul, exp_add]
  field_simp [(Real.sqrt_pos.2 he).ne']

/-- Signed half-arc log-radius conversion: the common squared factor e^{-v}
is precisely cancelled by the Jacobian up to ≤1.076. -/
theorem tail_jacobian {U : ℝ} (hU : 60≤U) (F : ℝ → ℝ)
    (hF : ∀ t, 0≤F t) (hi : IntervalIntegrable F volume 1 (B U)) :
    (∫ x in invB 1..U, exp (-B x)*F (B x)) ≤
      1.076*(∫ v in 1..B U, F v) := by
  have hB := (endpoint hU).1
  have hb : (1:ℝ)≤B U := by linarith
  have hu : 0≤U := by linarith
  let g (x : ℝ) := exp (-B x)*F (B x)
  have inv_cont : Continuous invB := by unfold invB; fun_prop
  let dI (v : ℝ) := exp (2*v)/√(exp (2*v)-1)
  have hder : ∀ v ∈ Ioo (min 1 (B U)) (max 1 (B U)), HasDerivAt invB (dI v) v := by
    intro v hv
    exact invB_deriv (by rw [min_eq_left hb] at hv; linarith [hv.1])
  have hder₀ (v : ℝ) (_ : v∈Ioo (min 1 (B U)) (max 1 (B U))) : 0≤dI v := by
    unfold dI; positivity
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (g := g) inv_cont.continuousOn hder hder₀
  rw [invB_B hu] at h
  change (∫ x in invB 1..U, g x) ≤ _
  rw [← h]
  rw [← intervalIntegral.integral_const_mul]
  have hn : ContinuousOn jac (Icc 1 (B U)) := by
    unfold jac
    apply ContinuousOn.inv₀ (by fun_prop)
    intro v hv
    have he := Real.exp_lt_one_iff.mpr (show -v<0 by linarith [hv.1])
    exact (Real.sqrt_pos.2 (by nlinarith [exp_pos (-v)])).ne'
  have hj : IntervalIntegrable (fun v => F v*jac v) volume 1 (B U) :=
    hi.mul_continuousOn (by rwa [Set.uIcc_of_le hb])
  have heq : (∫ v in 1..B U, (g ∘ invB) v*dI v) =
      ∫ v in 1..B U, F v*jac v := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [Set.uIcc_of_le hb] at hv
    unfold g dI
    simp only [Function.comp_apply, B_invB (show 0≤v by linarith [hv.1])]
    rw [show exp (-v)*F v*(exp (2*v)/√(exp (2*v)-1)) =
      F v*(exp (-v)*(exp (2*v)/√(exp (2*v)-1))) by ring, jac_eq (by linarith [hv.1])]
  rw [heq]
  apply intervalIntegral.integral_mono_on hb hj (hi.const_mul _)
  intro v hv
  exact (mul_le_mul_of_nonneg_left (jac_bound hv.1).2 (hF v)).trans_eq (mul_comm ..)

#print axioms tail_jacobian
end GBLinnikE2Jacobian

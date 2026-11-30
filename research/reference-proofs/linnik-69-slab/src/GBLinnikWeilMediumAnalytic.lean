import GBLinnikWeilShortBand
import GBLinnikWeilGeneralRowBound
import GBLinnikSmallHNumeric

open Real Set MeasureTheory
namespace GBLinnikWeilMediumAnalytic
open GBLinnikSmallScalar GBLinnikSmallJoint GBLinnikSmallHNumeric
open GBLinnikSmallHShape GBLinnikWeilCentralGrid GBLinnikWeilJointShape
open GBLinnikWeilActualArchimedean

lemma weight_nonprincipal_medium {U u L p sig T : ℝ} (hU : 16≤U) (hu : 0<u)
    (hScale : U=2*Real.pi/(u*cD^2)) (hL : 50≤L) (hp : p≤5.7)
    (hs0 : 0≤sig) (hs : sig≤4) (hT : 0≤T) :
    (1/2:ℝ)+max 0 (Real.log (u*cD/(2*Real.pi)) + p +
      (Real.log (T^2+sig))/2)/L ≤ (1/2:ℝ)+(5.7+T/U)/L := by
  have hU0 : 0<U := by linarith
  have hL0 : 0<L := by linarith
  have hTscale : 0<T+2 := by linarith
  have hc : 0<cD := by unfold cD; positivity
  have hA : u*cD/(2*Real.pi)=1/(cD*U) := by
    rw [hScale]
    field_simp [hu.ne',hc.ne',Real.pi_ne_zero]
  have hpos : 0≤5.7+T/U := by positivity
  gcongr
  apply max_le hpos
  rw [hA]
  have hh : (Real.log (T^2+sig))/2 ≤ Real.log (T+2) := by
    have ht : 0≤T^2+sig := by positivity
    by_cases h0 : T^2+sig=0
    · rw [h0,Real.log_zero,zero_div]
      exact Real.log_nonneg (by linarith)
    have h1 : T^2+sig≤(T+2)^2 := by nlinarith
    have h := Real.log_le_log (lt_of_le_of_ne ht (Ne.symm h0)) h1
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have hLog : Real.log (1/(cD*U))+Real.log (T+2) ≤ T/U := by
    rw [Real.log_div one_ne_zero (mul_ne_zero hc.ne' hU0.ne'),Real.log_one,
      zero_sub,neg_add_eq_sub,← Real.log_div hTscale.ne' (mul_ne_zero hc.ne' hU0.ne')]
    have h := Real.log_le_sub_one_of_pos (div_pos hTscale (mul_pos hc hU0))
    refine h.trans ?_
    apply (le_div_iff₀ hU0).2
    have hEq : ((T+2)/(cD*U)-1)*U = (T+2)/cD-U := by
      field_simp [hc.ne',hU0.ne']
    rw [hEq]
    unfold cD
    linarith
  linarith

theorem medium_moments {U : ℝ} (hU : 16 ≤ U) :
    (∫ t in Ioi 0, H (delta U) t) ≤ 1.47*√U ∧
    (∫ t in Ioi 0, t*H (delta U) t) ≤ 1.18*U*√U := by
  have hU₀ : 0 < U := by linarith
  have hδ := delta_pos U
  have hδ' := delta_ge hU₀
  have hv : (delta U)⁻¹ ≤ U+1 := by
    apply (inv_le_iff_one_le_mul₀ hδ).2
    have hx := (div_le_iff₀ (by positivity : 0 < U+1)).1 hδ'
    linarith
  have hD : (delta U)⁻¹ ≤ (17/16)*U := by linarith
  have hR : (√(delta U))⁻¹ ≤ (1.04:ℝ)*√U := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [inv_pow,mul_pow,Real.sq_sqrt hδ.le,Real.sq_sqrt hU₀.le]
    norm_num
    linarith
  have hR' : (delta U*√(delta U))⁻¹ ≤ 1.105*U*√U := by
    rw [mul_inv_rev]
    have hh := mul_le_mul hR hD (by positivity : 0 ≤ (delta U)⁻¹)
      (by positivity : 0 ≤ (1.04:ℝ)*√U)
    convert hh using 1
    ring
  have hx : (4:ℝ) ≤ √U := (Real.le_sqrt (by norm_num) hU₀.le).2 (by norm_num; exact hU)
  have hx' : (64:ℝ) ≤ U*√U := by
    have hh := mul_le_mul hU hx (by norm_num : (0:ℝ)≤4) hU₀.le
    norm_num at hh ⊢
    exact hh
  have hm := ints_H_upper hδ (delta_le hU₀.le)
  have hπ : 2/Real.pi ≤ (2/3:ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) Real.pi_gt_three.le
  have hπ' : 4/Real.pi^2 ≤ (4/9:ℝ) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    nlinarith [Real.pi_gt_three]
  constructor
  · have h := mul_le_mul exp_neg_half_le hR (by positivity : 0≤(√(delta U))⁻¹)
      (by norm_num : (0:ℝ)≤5/8)
    refine hm.1.trans ?_
    rw [div_eq_mul_inv]
    linarith only [h,hπ,hx]
  · have h := mul_le_mul exp_neg_half_le hR'
      (by positivity : 0≤(delta U*√(delta U))⁻¹) (by norm_num : (0:ℝ)≤5/8)
    refine hm.2.trans ?_
    rw [div_eq_mul_inv]
    nlinarith only [h,hπ',hx']

theorem actual_medium_weight {U u L t : ℝ} (hU : 16 ≤ U) (hu : 0 < u)
    (hS : U=2*π/(u*cD^2)) (hL : 50 ≤ L) (ht : 0 ≤ t) :
    scriptRhs u cD (9/2) 5.69300021 L t ≤ 0.614+t/(U*50) := by
  have hπ : (π/(9/2))^2+9/4 ≤ (4:ℝ) := by
    have h : π/(9/2) ≤ (1:ℝ) := (div_le_one (by norm_num)).2 (by linarith [Real.pi_lt_d6])
    have hh := pow_le_pow_left₀ (show 0 ≤ π/(9/2) by positivity) h 2
    exact (add_le_add hh le_rfl).trans (by norm_num)
  have hπ' : 0 ≤ (π/(9/2))^2+9/4 := by positivity
  have hx := weight_nonprincipal_medium hU hu hS hL
    (by norm_num : (5.69300021:ℝ) ≤ 5.7) hπ' hπ ht
  have hcp : 0 < cD := by norm_num [cD]
  have hlog : log (u*cD/(2*π)) = log (u*cD)-log (2*π) :=
    log_div (mul_pos hu hcp).ne' (by positivity)
  rw [hlog] at hx
  have he : scriptRhs u cD (9/2) 5.69300021 L t =
    1/2 + max 0 (log (u*cD)-log (2*π)+5.69300021+
       log (t^2+((π/(9/2))^2+9/4))/2)/L := by
    unfold scriptRhs
    ring_nf
  rw [he]
  refine hx.trans ?_
  have hU₀ : 0 < U := by linarith
  have h := div_le_div_of_nonneg_left (by positivity : 0 ≤ 5.7+t/U)
    (by norm_num : (0:ℝ)<50) hL
  calc
    _ ≤ 1/2+(5.7+t/U)/50 := add_le_add le_rfl h
    _ = _ := by rw [add_div,div_div]; ring

#print axioms medium_moments
#print axioms actual_medium_weight
end GBLinnikWeilMediumAnalytic

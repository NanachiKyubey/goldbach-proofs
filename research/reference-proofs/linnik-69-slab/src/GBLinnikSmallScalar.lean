import GBLinnikE2Scalar
import GBLinnikWeilExpCertificate

open Real
namespace GBLinnikSmallScalar
noncomputable section

def cD : ℝ := 23/10

lemma small_fraction_U {u U : ℝ} (hu : 0<u) (hu' : u≤1/250)
    (hU : U=2*Real.pi/(u*cD^2)) : 290≤U := by
  rw [hU]
  apply (le_div_iff₀ (by unfold cD; positivity)).2
  have hp := Real.pi_gt_d2
  unfold cD
  norm_num at hu' ⊢
  linarith

lemma normalizer {u U : ℝ} (hu : 0<u) (hU : U=2*Real.pi/(u*cD^2)) :
    √(u*cD)*√(2*Real.pi)*√U/(2*Real.pi) = (√cD)⁻¹ := by
  have hc : 0<cD := by unfold cD; positivity
  have hp : 0<2*Real.pi := by positivity
  have hU0 : 0<U := by rw [hU]; positivity
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg hu.le hc.le),
    Real.sq_sqrt hp.le,Real.sq_sqrt hU0.le,inv_pow,Real.sq_sqrt hc.le,hU]
  field_simp [hu.ne',hc.ne',Real.pi_ne_zero] <;> ring

lemma weight_nonprincipal {U u L p sig T : ℝ} (hU : 290≤U) (hu : 0<u)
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
    field_simp [hu.ne',hc.ne',Real.pi_ne_zero] <;> ring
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

lemma nonprincipal_final :
    ((0.614*1.6+0.022:ℝ)/((8/9)*√cD)) < 3/4 := by
  have hc : 1.516≤√cD := (Real.le_sqrt (by norm_num) (by unfold cD; norm_num)).2
    (by unfold cD; norm_num)
  have hd : 0<(8/9:ℝ)*√cD := by positivity [hc]
  apply (div_lt_iff₀ hd).2
  linarith

lemma principal_mid_final :
    ((0.35*2.4+0.0225:ℝ)/((5/6)*√cD)) < 3/4 := by
  have hc : 1.516≤√cD := (Real.le_sqrt (by norm_num) (by unfold cD; norm_num)).2
    (by unfold cD; norm_num)
  have hd : 0<(5/6:ℝ)*√cD := by positivity [hc]
  apply (div_lt_iff₀ hd).2
  linarith

lemma principal_far_final :
    ((0.61*1.3+0.022:ℝ)/((5/6)*√cD)) < 3/4 := by
  have hc : 1.516≤√cD := (Real.le_sqrt (by norm_num) (by unfold cD; norm_num)).2
    (by unfold cD; norm_num)
  have hd : 0<(5/6:ℝ)*√cD := by positivity [hc]
  apply (div_lt_iff₀ hd).2
  linarith

#print axioms normalizer
#print axioms weight_nonprincipal
#print axioms nonprincipal_final
end
end GBLinnikSmallScalar

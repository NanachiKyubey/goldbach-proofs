import GBLinnikMajorAnalyticGammaQuarter
import GBLinnikMajorAnalyticGammaLogTelescope
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Complex Finset Filter
open scoped Topology
namespace GBLinnikMajorAnalyticGammaQuarterSharp
open GBLinnikMajorAnalyticGammaQuarter GBLinnikMajorAnalyticGammaLogTelescope

noncomputable section

lemma ratio_exp {x : ℝ} (hx : 0<x) (t : ℝ) :
    x/‖p x t‖ = Real.exp (-(D t x)/2) := by
  have hN : 0<‖p x t‖ := hx.trans_le (by simpa only [p_re] using Complex.re_le_norm (p x t))
  have hs : ‖p x t‖^2=x^2+t^2 := by
    rw [Complex.sq_norm,normSq_apply,p_re,p_im]
    ring
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow,hs,← Real.exp_nat_mul,D]
  push_cast
  rw [show (2:ℝ)*(-(Real.log (1+t^2/x^2))/2) = -Real.log (1+t^2/x^2) by ring,
    Real.exp_neg,Real.exp_log (by positivity)]
  field_simp

lemma seq_log_prod {x : ℝ} (hx : 0<x) (t : ℝ) {N : ℕ} (hN : 0<N) :
    ‖GammaSeq (p x t) N‖ = ‖GammaSeq (x:ℂ) N‖*
      Real.exp (-(∑ j ∈ range (N+1), D t ((j:ℝ)+x))/2) := by
  rw [gammaSeq_ratio hx hN]
  have he (j : ℕ) :
      ((j:ℝ)+x)/‖(j:ℂ)+p x t‖=Real.exp (-(D t ((j:ℝ)+x))/2) := by
    rw [show (j:ℂ)+p x t=p ((j:ℝ)+x) t by unfold p; push_cast; ring]
    exact ratio_exp (by positivity) t
  simp_rw [he]
  rw [← Real.exp_sum,← Finset.sum_div,Finset.sum_neg_distrib]

lemma D_tendsto (t : ℝ) :
    Tendsto (fun N : ℕ => D t ((N:ℝ)+1+1/4)) atTop (𝓝 0) := by
  have hN : Tendsto (fun N : ℕ => (N:ℝ)+1+1/4) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith) tendsto_natCast_atTop_atTop
  have hq := (tendsto_pow_atTop (α:=ℝ) (show (2:ℕ)≠0 by decide)).comp hN
  have h0 := (tendsto_inv_atTop_zero.comp hq).const_mul (t^2)
  have h1 := h0.const_add 1
  have hL : ContinuousAt Real.log (1:ℝ) := Real.continuousAt_log one_ne_zero
  have h' := hL.tendsto.comp (show Tendsto
    (fun N : ℕ => 1+t^2*(((N:ℝ)+1+1/4)^2)⁻¹) atTop (𝓝 1) by
      simpa only [Function.comp_def,mul_zero,add_zero] using h1)
  simpa only [Function.comp_def,D,div_eq_mul_inv,Real.log_one] using h'

/-- Sharp quarter-versus-half comparison with the telescoped factor
`exp (−log(1+16*t²)/8)`. -/
theorem normalized_quarter_sharp (t : ℝ) :
    ‖Gamma (p (1/4) t)‖*‖Gamma (((1/2:ℝ):ℂ))‖ ≤
      ‖Gamma (((1/4:ℝ):ℂ))‖*‖Gamma (p (1/2) t)‖ *
        Real.exp (-(D t (1/4))/8) := by
  have h₀ := ((GammaSeq_tendsto_Gamma (p (1/4) t)).norm).mul
    ((GammaSeq_tendsto_Gamma (((1/2:ℝ):ℂ))).norm)
  have h₁ := ((GammaSeq_tendsto_Gamma (((1/4:ℝ):ℂ))).norm).mul
    ((GammaSeq_tendsto_Gamma (p (1/2) t)).norm)
  have hc : ContinuousAt Real.exp (-(D t (1/4)-0)/8) := Real.continuous_exp.continuousAt
  have h₂ := hc.tendsto.comp (((D_tendsto t).const_sub (D t (1/4))).neg.div_const 8)
  apply le_of_tendsto_of_tendsto h₀
    (show Tendsto (fun N : ℕ =>
      ‖GammaSeq (((1/4:ℝ):ℂ)) N‖*‖GammaSeq (p (1/2) t) N‖ *
      Real.exp (-(D t (1/4)-D t ((N:ℝ)+1+1/4))/8)) atTop _ by
      simpa only [sub_zero,Function.comp_def] using h₁.mul h₂)
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [seq_log_prod (by norm_num : (0:ℝ)<1/4) t hN,
      seq_log_prod (by norm_num : (0:ℝ)<1/2) t hN]
  have hl := finite_drop t (N+1)
  rw [Nat.cast_succ,Finset.sum_sub_distrib] at hl
  have hE : Real.exp (-(∑ j ∈ range (N+1), D t ((j:ℝ)+1/4))/2) ≤
      Real.exp (-(∑ j ∈ range (N+1), D t ((j:ℝ)+1/2))/2) *
        Real.exp (-(D t (1/4)-D t ((N:ℝ)+1+1/4))/8) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith
  have h' := mul_le_mul_of_nonneg_left hE (show
    0≤‖GammaSeq (((1/4:ℝ):ℂ)) N‖*‖GammaSeq (((1/2:ℝ):ℂ)) N‖ by positivity)
  convert h' using 1 <;> ring

lemma log_gain {t : ℝ} (ht : t≠0) :
    Real.sqrt 2 * Real.exp (-(D t (1/4))/8) ≤ |t|^(-(1/4:ℝ)) := by
  have ha : 0 < |t| := abs_pos.mpr ht
  have hp : 0 < (16:ℝ)*|t|^2 := by positivity
  have h := Real.log_le_log hp (show (16:ℝ)*|t|^2≤1+t^2/(1/4:ℝ)^2 by
    rw [sq_abs]
    norm_num
    nlinarith)
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,
    show (16:ℝ)=2^4 by norm_num,Real.log_pow] at h
  rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
    Real.rpow_def_of_pos ha,← Real.exp_add,Real.exp_le_exp]
  unfold D
  norm_num at h ⊢
  linarith

lemma half_norm_bound (t : ℝ) :
    ‖Gamma (p (1/2) t)‖ ≤ Real.sqrt Real.pi*Real.sqrt 2*Real.exp (-(Real.pi/2)*|t|) := by
  have hP : p (1/2) t = GBLinnikMajorAnalyticCriticalGamma.rho t := by
    unfold p GBLinnikMajorAnalyticCriticalGamma.rho
    push_cast
    rfl
  rw [hP]
  have hpos : 0 ≤ Real.sqrt Real.pi*Real.sqrt 2*Real.exp (-(Real.pi/2)*|t|) := by positivity
  apply (sq_le_sq₀ (norm_nonneg _) hpos).mp
  rw [GBLinnikMajorAnalyticCriticalGamma.gamma_norm_sq,mul_pow,mul_pow,
    Real.sq_sqrt Real.pi_pos.le,Real.sq_sqrt (by norm_num),← Real.exp_nat_mul]
  have hE := GBLinnikMajorAnalyticAmplitudeDecay.cosh_exp_abs (Real.pi*t)
  rw [abs_mul,abs_of_pos Real.pi_pos] at hE
  calc
    _ ≤ Real.pi/(Real.exp (Real.pi*|t|)/2) :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hE
    _ = _ := by
      push_cast
      rw [show (2:ℝ)*(-(Real.pi/2)*|t|) = -(Real.pi*|t|) by ring,Real.exp_neg]
      ring

/-- Fully elementary |t|^{-1/4} decay with coefficient 4, via normalized
Euler products and exact Gamma(1/2+it) reflection. -/
theorem gamma_quarter_bound_sharp {t : ℝ} (ht : t≠0) :
    ‖Gamma (p (1/4) t)‖ ≤ 4*|t|^(-(1/4:ℝ))*Real.exp (-(Real.pi/2)*|t|) := by
  have h := normalized_quarter_sharp t
  have hb : ‖Gamma (((1/2:ℝ):ℂ))‖ = Real.sqrt Real.pi := by
    rw [show (((1/2:ℝ):ℂ)) = GBLinnikMajorAnalyticCriticalGamma.rho 0 by
       unfold GBLinnikMajorAnalyticCriticalGamma.rho
       push_cast
       norm_num]
    rw [← Real.sqrt_sq (norm_nonneg _),GBLinnikMajorAnalyticCriticalGamma.gamma_norm_sq]
    simp
  have ha : ‖Gamma (((1/4:ℝ):ℂ))‖ ≤ 4 := by
    rw [Complex.Gamma_ofReal,Complex.norm_real,Real.norm_of_nonneg
      (Real.Gamma_pos_of_pos (by norm_num)).le]
    exact gamma_real_quarter_le_four
  rw [hb] at h
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.2 Real.pi_pos)
  calc
    _ ≤ _ := h
    _ ≤ 4*(Real.sqrt Real.pi*Real.sqrt 2*Real.exp (-(Real.pi/2)*|t|))*
        Real.exp (-(D t (1/4))/8) :=
      mul_le_mul_of_nonneg_right (mul_le_mul ha (half_norm_bound t) (norm_nonneg _) (by norm_num)) (by positivity)
    _ = (4*Real.exp (-(Real.pi/2)*|t|)*Real.sqrt Real.pi)*
        (Real.sqrt 2*Real.exp (-(D t (1/4))/8)) := by ring
    _ ≤ _ := by
      have h' := mul_le_mul_of_nonneg_left (log_gain ht)
        (show 0≤4*Real.exp (-(Real.pi/2)*|t|)*Real.sqrt Real.pi by positivity)
      convert h' using 1 <;> ring

end
end GBLinnikMajorAnalyticGammaQuarterSharp
#print axioms GBLinnikMajorAnalyticGammaQuarterSharp.normalized_quarter_sharp
#print axioms GBLinnikMajorAnalyticGammaQuarterSharp.gamma_quarter_bound_sharp

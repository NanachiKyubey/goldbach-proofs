import GBLinnikMajorAnalyticCriticalGamma
import GBLinnikMajorAnalyticAmplitudeDecay
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

open Complex Filter Set Finset
open scoped Topology
namespace GBLinnikMajorAnalyticGammaQuarter

noncomputable section

def p (x t : ℝ) : ℂ := (x:ℂ)+(t:ℂ)*I

lemma p_re (x t : ℝ) : (p x t).re=x := by simp [p,mul_re]
lemma p_im (x t : ℝ) : (p x t).im=t := by simp [p,mul_im]

lemma gammaSeq_ratio {x t : ℝ} (hx : 0<x) {N : ℕ} (hN : 0<N) :
    ‖GammaSeq (p x t) N‖ = ‖GammaSeq (x:ℂ) N‖ *
      ∏ j ∈ range (N+1), (((j:ℝ)+x)/‖(j:ℂ)+p x t‖) := by
  have hN' : (0:ℝ)<N := by exact_mod_cast hN
  have he (j : ℕ) : ‖(x:ℂ)+(j:ℂ)‖ = (j:ℝ)+x := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    ring
  have hp (j : ℕ) : ‖(j:ℂ)+p x t‖=‖p x t+(j:ℂ)‖ := by rw [add_comm]
  have hsum : (∏ j ∈ range (N+1), ((j:ℝ)+x)) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => by positivity)
  unfold GammaSeq
  rw [norm_div,norm_div,norm_mul,norm_mul,norm_natCast]
  simp_rw [← Complex.ofReal_natCast N,norm_cpow_eq_rpow_re_of_pos hN',p_re,ofReal_re,
    norm_prod,he, hp,Finset.prod_div_distrib]
  field_simp

lemma product_term_mono {a b t : ℝ} (ha : 0<a) (hab : a≤b) :
    a/‖p a t‖ ≤ b/‖p b t‖ := by
  have hb := ha.trans_le hab
  have hEq (x : ℝ) : ‖p x t‖^2=x^2+t^2 := by
    rw [Complex.sq_norm,normSq_apply,p_re,p_im]
    ring
  have hA : 0<‖p a t‖ := ha.trans_le (by simpa [p_re] using Complex.re_le_norm (p a t))
  have hB : 0<‖p b t‖ := hb.trans_le (by simpa [p_re] using Complex.re_le_norm (p b t))
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow,div_pow,hEq,hEq,div_le_div_iff₀ (by positivity) (by positivity)]
  have h := pow_le_pow_left₀ ha.le hab 2
  have h' := mul_le_mul_of_nonneg_right h (sq_nonneg t)
  nlinarith only [h']

/-- Normalized Gamma magnitude increases with the real part. Euler's product
gives the order term by term, without complex Stirling. -/
theorem normalized_magnitude {a b t : ℝ} (ha : 0<a) (hab : a≤b) :
    ‖Gamma (p a t)‖*‖Gamma (b:ℂ)‖ ≤ ‖Gamma (a:ℂ)‖*‖Gamma (p b t)‖ := by
  have hb := ha.trans_le hab
  have hA := ((GammaSeq_tendsto_Gamma (p a t)).norm).mul ((GammaSeq_tendsto_Gamma (b:ℂ)).norm)
  have hB := ((GammaSeq_tendsto_Gamma (a:ℂ)).norm).mul ((GammaSeq_tendsto_Gamma (p b t)).norm)
  refine le_of_tendsto_of_tendsto hA hB ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hp (r : ℝ) (j : ℕ) : (j:ℂ)+p r t=p ((j:ℝ)+r) t := by
    unfold p
    push_cast
    ring
  have hProd :
      (∏ j ∈ range (N+1), (((j:ℝ)+a)/‖(j:ℂ)+p a t‖)) ≤
        ∏ j ∈ range (N+1), (((j:ℝ)+b)/‖(j:ℂ)+p b t‖) := by
    apply Finset.prod_le_prod₀
    · intro j _
      positivity
    · intro j _
      rw [hp a,hp b]
      exact product_term_mono (by positivity) (by linarith)
  rw [gammaSeq_ratio ha hN,gammaSeq_ratio hb hN]
  have h := mul_le_mul_of_nonneg_left hProd
    (show 0≤‖GammaSeq (a:ℂ) N‖*‖GammaSeq (b:ℂ) N‖ by positivity)
  convert h using 1 <;> ring

lemma gamma_real_quarter_le_four : Real.Gamma (1/4) ≤ 4 := by
  have hTwo : Real.Gamma 2 = 1 := by norm_num
  have hG : Real.Gamma (5/4) ≤ 1 := by
    have HH : ∀ ⦃x : ℝ⦄, x∈Set.Ioi (0:ℝ) → ∀ ⦃y : ℝ⦄, y∈Set.Ioi (0:ℝ) →
        ∀ ⦃a b : ℝ⦄, 0≤a → 0≤b → a+b=1 →
          Real.Gamma (a•x+b•y) ≤ a•Real.Gamma x+b•Real.Gamma y := Real.convexOn_Gamma.2
    have h := HH
      (show (1:ℝ)∈Set.Ioi 0 by norm_num) (show (2:ℝ)∈Set.Ioi 0 by norm_num)
      (a:=(3/4:ℝ)) (b:=(1/4:ℝ)) (by norm_num) (by norm_num) (by norm_num)
    simp only [smul_eq_mul,Real.Gamma_one,hTwo,mul_one] at h
    convert h using 1 <;> norm_num
  have hrec := Real.Gamma_add_one (show (1/4:ℝ) ≠ 0 by norm_num)
  norm_num at hrec
  linarith

/-- Explicit elementary quarter-line Gamma envelope 4√2, matching the ordinary
major-arc script coefficient, but not its sharper Binet dyadic coefficient. -/
theorem gamma_quarter_bound (t : ℝ) :
    ‖Gamma (p (1/4) t)‖ ≤ 4*Real.sqrt 2*Real.exp (-(Real.pi/2)*|t|) := by
  have h := normalized_magnitude (a:=1/4) (b:=1/2) (t:=t) (by norm_num) (by norm_num)
  have hA : ‖Gamma (((1/4:ℝ):ℂ))‖ = Real.Gamma (1/4) := by
    rw [Complex.Gamma_ofReal,Complex.norm_real,Real.norm_of_nonneg
      (Real.Gamma_pos_of_pos (by norm_num)).le]
  have hB : ‖Gamma (((1/2:ℝ):ℂ))‖ = Real.sqrt Real.pi := by
    rw [show (((1/2:ℝ):ℂ)) = GBLinnikMajorAnalyticCriticalGamma.rho 0 by
       unfold GBLinnikMajorAnalyticCriticalGamma.rho
       push_cast
       norm_num]
    rw [← Real.sqrt_sq (norm_nonneg _),GBLinnikMajorAnalyticCriticalGamma.gamma_norm_sq]
    simp
  rw [hA,hB] at h
  have hk : ‖Gamma (p (1/2) t)‖ ≤
      Real.sqrt Real.pi*Real.sqrt 2*Real.exp (-(Real.pi/2)*|t|) := by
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
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.2 Real.pi_pos)
  have h' := h.trans (mul_le_mul gamma_real_quarter_le_four hk (norm_nonneg _)
    (show (0:ℝ)≤4 by norm_num))
  convert h' using 1 <;> ring

end
end GBLinnikMajorAnalyticGammaQuarter
#print axioms GBLinnikMajorAnalyticGammaQuarter.gamma_quarter_bound

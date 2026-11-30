import GBLinnikMajorAnalyticQuarterActualIntegral
import GBLinnikMajorAnalyticQuarterShape
import GBLinnikE2SignedGamma

open Complex MeasureTheory
namespace GBLinnikMajorAnalyticQuarterCert
open GBLinnikMajorAnalyticQuarterActualIntegral
open GBLinnikMajorAnalyticQuarterShape
open GBLinnikMajorAnalyticGammaLaplace (K)
open GBLinnikMajorAnalyticGammaQuarter
open GBLinnikMajorAnalyticCompletedZeros
open GBLinnikMajorAnalyticContourPrincipal
open GBLinnikE2SignedGamma

noncomputable section

lemma gamma_threequarter_le : Real.Gamma (3/4) ≤ √(√Real.pi) := by
  have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
    (s:=1/2) (t:=1) (a:=1/2) (b:=1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [Real.Gamma_one, Real.Gamma_one_half_eq,Real.one_rpow,mul_one,← Real.sqrt_eq_rpow] at h
  convert h using 1 <;> norm_num

def pref : ℝ :=
  (4/(2*Real.pi))*√(√Real.pi)*(1+(2/Real.pi)^(3/4:ℝ))

lemma T_Z {lam : ℝ} (hlam : 0<lam) (u : ℝ) :
    T (Z lam u)=√(1+u^2) := by
  unfold T
  rw [norm_Z hlam,Z_re,exp_B]
  field_simp

theorem concrete_envelope {lam u q c A : ℝ} (hlam : 0<lam) (hq : 1≤q) (hc : 0≤c) (hA : 0≤A) :
    (GBLinnikMajorAnalyticQuarterIntegral.boundHalf (Z lam u) 1 q c A+
     GBLinnikMajorAnalyticQuarterIntegral.boundHalf (Z lam u) (-1) q c A)/(2*Real.pi) ≤
      pref*lam^(-(1/4:ℝ))*(1+√|u|)*
        (A+(9/2)*(Real.log (q*(|u|+5))+1+c)) := by
  have hZ : 0<(Z lam u).re := by rwa [Z_re]
  have hh := shape hZ hq hc hA
  have hR : T (Z lam u)≤1+|u| := by
    rw [T_Z hlam]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [sq_abs u,abs_nonneg u]⟩
  have hR' : (T (Z lam u))^(1/2:ℝ) ≤ 1+√|u| := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [hR,Real.sq_sqrt (abs_nonneg u),Real.sqrt_nonneg |u|]⟩
  have hlog : logFactor (Z lam u) q c A ≤ A+(9/2)*(Real.log (q*(|u|+5))+1+c) := by
    have hl : Real.log (q*(4+(3/4)*T (Z lam u))) ≤ Real.log (q*(|u|+5)) := by
      have hq0 : 0<q := by linarith
      have hT : 0≤T (Z lam u) := by unfold T; positivity
      exact Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg u]) hq0.le)
    unfold logFactor
    linarith
  have hsc : (T (Z lam u))^(1/2:ℝ)+(2/Real.pi)^(3/4:ℝ) ≤
      (1+(2/Real.pi)^(3/4:ℝ))*(1+√|u|) := by
    nlinarith only [hR',mul_nonneg (show 0≤(2/Real.pi)^(3/4:ℝ) by positivity)
      (Real.sqrt_nonneg |u|)]
  rw [Z_re] at hh
  apply hh.trans
  have h1 := mul_le_mul_of_nonneg_right gamma_threequarter_le (show 0≤lam^(-(1/4:ℝ)) by positivity)
  have hT : 0≤T (Z lam u) := by unfold T; positivity
  have h2 := mul_le_mul h1 hsc (by positivity) (by positivity)
  have h3 := mul_le_mul h2 hlog (logFactor_nonneg hZ hq hc hA) (by positivity)
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0≤(4/(2*Real.pi):ℝ) by positivity)
  convert h4 using 1 <;> (try unfold pref) <;> ring

end
end GBLinnikMajorAnalyticQuarterCert
#print axioms GBLinnikMajorAnalyticQuarterCert.concrete_envelope

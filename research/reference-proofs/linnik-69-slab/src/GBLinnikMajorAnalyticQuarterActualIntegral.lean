import GBLinnikMajorAnalyticQuarterIntegral
import GBLinnikMajorAnalyticLogDerivCont

open Complex Set MeasureTheory
namespace GBLinnikMajorAnalyticQuarterActualIntegral
open GBLinnikMajorAnalyticQuarterIntegral GBLinnikMajorAnalyticGammaQuarter
open GBLinnikMajorAnalyticGammaLaplace (K)
open GBLinnikMajorAnalyticContourVertical
open GBLinnikMajorAnalyticContourLeftNorm GBLinnikMajorAnalyticContourPrincipalNorm
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticCompletedZeros.Primitive
open GBLinnikMajorAnalyticHadamardInputs GBLinnikMajorAnalyticRowsRepeated
open GBLinnikMajorAnalyticContourPrincipal GBLinnikMajorAnalyticContourXiArch
open XiZeros GBLinnikMajorAnalyticXiCore
noncomputable section
set_option maxHeartbeats 1000000

private theorem actual_full_integral {z : ℂ} (hz : 0<z.re) {q c A : ℝ}
    (hq : 1≤q) (hc : 0≤c) (hA : 0≤A) (G : ℂ → ℂ)
    (hCont : Continuous (fun t : ℝ => G (p (1/4) t)))
    (hG : ∀ t : ℝ, ‖G (p (1/4) t)‖ ≤ A+(9/2)*(Real.log (q*(|t|+4))+1+c)) :
    ‖(1/(2*Real.pi):ℝ) • (∫ t : ℝ, G (p (1/4) t)*K z (p (1/4) t))‖ ≤
      (boundHalf z 1 q c A + boundHalf z (-1) q c A)/(2*Real.pi) := by
  apply vertical_full_bound hz hq hc hA G hG
  let C := A+(9/2)*(4*q+c+1)
  have hC : 0≤C := by dsimp [C]; positivity
  apply vertical_integrable_of_poly (G:=G) hz (a:=1/4) (by norm_num) hC 1 hCont
  intro t
  have hG' := hG t
  have hq0 : 0<q := by linarith
  have hL := Real.log_le_sub_one_of_pos (show 0<q*(|t|+4) by positivity)
  change ‖G (p (1/4) t)‖ ≤ _
  rw [pow_one]
  unfold C
  nlinarith only [hG',hL,abs_nonneg t,mul_nonneg hA (abs_nonneg t),
    mul_nonneg hq0.le (abs_nonneg t),mul_nonneg hc (abs_nonneg t)]

/-- Explicit logarithmic, sign-resolved error on the actual nonprincipal
quarter contour. No assumed Binet bound or zero-count theorem is used. -/
theorem nonprincipal_error {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) (hGRH : rightNonvanishing)
    {z : ℂ} (hz : 0<z.re) :
    ‖(1/(2*Real.pi):ℝ) • (∫ t : ℝ, -logDeriv χ.LFunction (p (1/4) t)*K z (p (1/4) t))‖ ≤
      (boundHalf z 1 q 0 (23/4) + boundHalf z (-1) q 0 (23/4))/(2*Real.pi) := by
  have hh (t : ℝ) : χ.LFunction (p (1/4) t) ≠ 0 := by
    intro h
    have hX := (completion_zero_iff χ hGRH hχ hp (p (1/4) t)).mpr
      ⟨by rw [p_re]; norm_num,by rw [p_re]; norm_num,h⟩
    have hE := GBLinnikMajorAnalyticHadamardInputs.zero_re χ hχ hp hGRH ⟨p (1/4) t,hX⟩
    change (p (1/4) t).re=1/2 at hE
    rw [p_re] at hE
    norm_num at hE
  have hAna : AnalyticOnNhd ℂ χ.LFunction univ :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd isOpen_univ
  have hP : Continuous (fun t : ℝ => p (1/4) t) := by unfold p; fun_prop
  have hC := GBLinnikMajorAnalyticLogDerivCont.negLogDeriv_continuous hP (fun _ => hAna _ (mem_univ _)) hh
  have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
  apply actual_full_integral (G:=fun z => -logDeriv χ.LFunction z) hz hq (by norm_num) (by norm_num) hC
  intro t
  rw [norm_neg]
  have h := nonprincipal_left_norm χ hχ hp hGRH t
  change ‖logDeriv χ.LFunction (p (1/4) t)‖ ≤ _ at h
  unfold rowBudget at h
  linarith only [h]

/-- The corresponding error bound for the exact principal pole-residue
formula. The 32/15 row offset is retained explicitly. -/
theorem principal_error (hGRH : rightNonvanishing) {z : ℂ} (hz : 0<z.re) :
    ‖(1/(2*Real.pi):ℝ) • (∫ t : ℝ, G₁ (p (1/4) t)*K z (p (1/4) t))‖ ≤
      (boundHalf z 1 1 (32/15) 13 + boundHalf z (-1) 1 (32/15) 13)/(2*Real.pi) := by
  have hh (t : ℝ) : F₁ (p (1/4) t) ≠ 0 := by
    intro h
    have hx := (F₁_zero_iff (show 0<(p (1/4) t).re by rw [p_re]; norm_num)).mp h
    obtain ⟨r,hr⟩ := (xi_zeros_are_nontrivial_zeros _).mp hx
    have he := xi_zero_re hGRH r
    rw [← hr,p_re] at he
    norm_num at he
  have hP : Continuous (fun t : ℝ => p (1/4) t) := by unfold p; fun_prop
  have hpole (t : ℝ) : p (1/4) t-1 ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    rw [sub_re,p_re,one_re,zero_re] at he
    norm_num at he
  have hCont : Continuous (fun t : ℝ => G₁ (p (1/4) t)) := by
    unfold G₁
    apply Continuous.add
    · exact GBLinnikMajorAnalyticLogDerivCont.negLogDeriv_continuous hP
        (fun _ => F₁_entire _ (mem_univ _)) hh
    · exact continuous_const.div (hP.sub continuous_const) hpole
  apply actual_full_integral hz (by norm_num) (by norm_num) (by norm_num) G₁ hCont
  intro t
  have h := principal_left_norm hGRH t
  change ‖G₁ (p (1/4) t)‖ ≤ _ at h
  unfold rowBudget at h
  norm_num at h ⊢
  linarith only [h]

end
end GBLinnikMajorAnalyticQuarterActualIntegral
#print axioms GBLinnikMajorAnalyticQuarterActualIntegral.nonprincipal_error
#print axioms GBLinnikMajorAnalyticQuarterActualIntegral.principal_error

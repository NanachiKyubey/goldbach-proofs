import GBLinnikMajorAnalyticActualWindow
import GBLinnikWeilRightDecomp
import GBLinnikWeilEulerBound
import GBLinnikRowConstant
import GBLinnikWeilDigammaEuler

open Complex Filter Finset
open scoped Topology
namespace GBLinnikMajorAnalyticPrincipalBudget
open GBLinnikMajorAnalyticRowsRepeated GBLinnikMajorAnalyticCompletedZeros
  GBLinnikMajorAnalyticGlobalRow GBLinnikMajorAnalyticXiRow
  GBLinnikMajorAnalyticXiCore GBLinnikWeilRightDecomp XiZeros

private theorem completed_logDeriv {s : ℂ} (hs : 1 < s.re) :
    logDeriv completedRiemannZeta s = logDeriv riemannZeta s + logDeriv Gammaℝ s := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have hG := Gammaℝ_ne_zero_of_re_pos (show 0 < s.re by linarith)
  have hz := riemannZeta_ne_zero_of_one_lt_re hs
  have hΛ : completedRiemannZeta s ≠ 0 := by
    rw [riemannZeta_def_of_ne_zero hs0, div_ne_zero_iff] at hz
    exact hz.1
  have hD : DifferentiableAt ℂ Gammaℝ s := by
    have h := (differentiable_Gammaℝ_inv s).inv (inv_ne_zero hG)
    change DifferentiableAt ℂ (fun z => ((Gammaℝ z)⁻¹)⁻¹) s at h
    simpa only [inv_inv] using h
  have hEq : riemannZeta =ᶠ[𝓝 s] (fun z => completedRiemannZeta z / Gammaℝ z) := by
    have hmem : {z : ℂ | (0:ℝ) < z.re} ∈ 𝓝 s :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by show 0 < s.re; linarith)
    filter_upwards [hmem] with z hz
    have hz' : 0 < z.re := hz
    exact riemannZeta_def_of_ne_zero (show z ≠ 0 by rintro rfl; norm_num at hz')
  have hh := (logDeriv_congr_nhds hEq).eq_of_nhds
  rw [logDeriv_fun_div s hΛ hG (differentiableAt_completedZeta hs0 hs1) hD] at hh
  rw [hh]
  ring

theorem principal_completed_row_upper (t : ℝ) :
    2*(logDeriv completedRiemannZeta (point (5/2) t)).re ≤ rowBudget 1 t := by
  let s := point (5/2) t
  have hS : s.re = 5/2 := by simp [s,point,Complex.mul_re]
  have hI : s.im=t := by simp [s,point,Complex.mul_im]
  have hΓ := Gammaℝ_ne_zero_of_re_pos (show 0 < s.re by rw [hS]; norm_num)
  have hg : logDeriv Gammaℝ s = (-Complex.log (Real.pi:ℂ)+Complex.digamma (s/2))/2 := by
    have hEven : (1 : DirichletCharacter ℂ 1).Even := by
      change (1 : DirichletCharacter ℂ 1) (-1) = 1
      rw [Subsingleton.elim (-1 : ZMod 1) 1, map_one]
    have hDef : (1 : DirichletCharacter ℂ 1).gammaFactor = Gammaℝ := funext hEven.gammaFactor_def
    have hh := logDeriv_gammaFactor_eq_digamma
      (χ := (1 : DirichletCharacter ℂ 1)) (z := s) (by rwa [hDef])
    simpa only [ite_eq_left hEven,add_zero,hDef] using hh
  have hζ : (logDeriv riemannZeta s).re ≤ 3/4 := by
    have hu := GBLinnikWeilEulerBound.norm_right_le (1 : DirichletCharacter ℂ 1) t
    rw [neg_div,norm_neg] at hu
    have hh : ‖logDeriv riemannZeta s‖ ≤ 3/4 := by
      simpa only [logDeriv_apply,DirichletCharacter.LFunction_modOne_eq,
        GBLinnikWeilDirichletPrime.s, s, point] using hu
    exact (Complex.re_le_norm _).trans hh
  let w := s/2
  have hWr : w.re = 5/4 := by
    change (s/((2:ℝ):ℂ)).re = _
    rw [div_ofReal_re,hS]
    norm_num
  have hWi : w.im = t/2 := by
    change (s/((2:ℝ):ℂ)).im = _
    rw [div_ofReal_im,hI]
  have hg₁ : (Complex.digamma w).re ≤ Real.log ((5/4:ℝ)^2+(t/2)^2)/2+1 := by
    have h := GBLinnikDigammaUpper.digamma_re_le_from_euler
      (show 1 ≤ w.re by rw [hWr]; norm_num)
      (GBLinnikWeilDigammaEuler.tendsto_euler_digamma (by rw [hWr]; norm_num))
    simpa only [hWr,hWi] using h
  have hpoint : 1 < s.re := by rw [hS]; norm_num
  have heq : 2*(logDeriv completedRiemannZeta s).re =
      -Real.log Real.pi + (Complex.digamma w).re + 2*(logDeriv riemannZeta s).re := by
    rw [completed_logDeriv hpoint,hg]
    change 2*(logDeriv riemannZeta s + (-Complex.log (Real.pi:ℂ)+Complex.digamma w)/((2:ℝ):ℂ)).re = _
    rw [add_re,div_ofReal_re,add_re,neg_re,log_re,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    ring
  change 2*(logDeriv completedRiemannZeta s).re ≤ _
  rw [heq]
  unfold rowBudget
  have h := GBLinnikRowConstant.row_offset (q:=1) (x:=5/4) (t:=t)
    (by norm_num) (by norm_num) (by norm_num) hg₁ hζ (by positivity)
  norm_num at h ⊢
  exact h

theorem pole_budget {s : ℂ} (hs : s.re = 5/2) :
    2*s⁻¹.re+2*(s-1)⁻¹.re ≤ 32/15 := by
  have h (u : ℂ) (hu : 0 < u.re) : (u⁻¹).re ≤ 1/u.re := by
    rw [inv_re,normSq_apply]
    apply (div_le_div_iff₀ (show 0 < u.re*u.re+u.im*u.im by nlinarith [sq_nonneg u.im]) hu).mpr
    nlinarith only [sq_nonneg u.im]
  have h1 := h s (by rw [hs]; norm_num)
  have hR : (s-1).re = 3/2 := by rw [sub_re,one_re,hs]; norm_num
  have h2 := h (s-1) (by rw [hR]; norm_num)
  rw [hs] at h1
  rw [hR] at h2
  linarith only [h1,h2]

theorem xi_row_budget (t : ℝ) :
    2*(logDeriv riemannXi (point (5/2) t)).re ≤ rowBudget 1 t+32/15 := by
  have h := principal_completed_row_upper t
  have hR : (point (5/2) t).re = 5/2 := by simp [point,Complex.mul_re]
  have hp := pole_budget hR
  rw [xi_logDeriv_right (by rw [hR]; norm_num),add_re,add_re]
  linarith only [h,hp]

abbrev RepeatedXi := Σ z : NontrivialZero, Fin (analyticOrderNatAt riemannZeta z.val)

theorem principal_finite_budget (hGRH : rightNonvanishing) (t : ℝ) (Z : Finset RepeatedXi) :
    (∑ j ∈ Z, 4/(4+(t-j.1.val.im)^2)) ≤ rowBudget 1 t+32/15 := by
  have h := xi_row hGRH (σ:=5/2) (by norm_num) t
  norm_num [lorentz] at h
  have h' := repeat_hasSum (fun z : NontrivialZero => analyticOrderNatAt riemannZeta z.val)
    (fun z => 4/(4+(t-z.val.im)^2)) (fun _ => by positivity) h
  calc
    _ ≤ ∑' j : RepeatedXi, 4/(4+(t-j.1.val.im)^2) :=
      h'.summable.sum_le_tsum Z (fun _ _ => by positivity)
    _ = _ := h'.tsum_eq
    _ ≤ _ := xi_row_budget t

end GBLinnikMajorAnalyticPrincipalBudget
#print axioms GBLinnikMajorAnalyticPrincipalBudget.xi_row_budget

#print axioms GBLinnikMajorAnalyticPrincipalBudget.principal_finite_budget

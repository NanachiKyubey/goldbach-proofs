import GBLinnikMajorAnalyticGlobalRow
import Lc.XiZeros
import Lc.LiCriterion.Pringsheim

open Complex Filter Set
open scoped ComplexConjugate Topology
namespace GBLinnikMajorAnalyticXiCore
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticGlobalRow XiZeros

theorem xi_entire : Differentiable ℂ riemannXi := by
  have h := differentiable_completedZeta₀
  unfold riemannXi
  fun_prop

theorem xi_FE (s : ℂ) : riemannXi s = riemannXi (1-s) := by
  unfold riemannXi
  rw [completedRiemannZeta₀_one_sub]
  ring

theorem xi_conj (s : ℂ) : riemannXi (conj s) = conj (riemannXi s) := by
  have h2 : (starRingEnd ℂ) (2 : ℂ) = (2 : ℂ) := by
    simpa using (map_natCast (starRingEnd ℂ) 2)
  unfold riemannXi
  simp [LiCriterion.completedRiemannZeta₀_conj, h2, map_add, map_mul, map_sub]

theorem riemann_nonvanishing_right (hGRH : rightNonvanishing) {s : ℂ}
    (hs : 1/2 < s.re) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have h := hGRH 1 (1 : DirichletCharacter ℂ 1) s hs (Or.inr hs1)
  simpa only [DirichletCharacter.LFunction_modOne_eq] using h

theorem xi_zero_re (hGRH : rightNonvanishing) (z : NontrivialZero) : z.val.re = 1/2 := by
  rcases lt_trichotomy z.val.re (1/2) with h | h | h
  · have hz : riemannXi z.val = 0 :=
      (xi_zeros_are_nontrivial_zeros _).2 ⟨z,rfl⟩
    rw [xi_FE] at hz
    obtain ⟨z',hz'⟩ := (xi_zeros_are_nontrivial_zeros _).1 hz
    have h' : 1/2 < z'.val.re := by
      rw [← hz',sub_re,one_re]
      linarith
    exact False.elim (riemann_nonvanishing_right hGRH h' (by intro he; have hh := z'.property.2.2; rw [he] at hh; norm_num at hh) z'.property.1)
  · exact h
  · exact False.elim (riemann_nonvanishing_right hGRH h (by intro he; have hh := z.property.2.2; rw [he] at hh; norm_num at hh) z.property.1)

private theorem xi_factor {s : ℂ} (hs : s ≠ 0) (hs' : s ≠ 1) :
    riemannXi s = (1/2 : ℂ)*s*(s-1)*completedRiemannZeta s := by
  exact XiZeros.xi_eq_half_s_sm1_Lambda hs hs'

noncomputable def xiUndo (s : ℂ) : ℂ :=
  ((1/2:ℂ)*s*(s-1))⁻¹ * (Gammaℝ s)⁻¹

theorem xi_order_eq_zeta {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    analyticOrderNatAt riemannXi s = analyticOrderNatAt riemannZeta s := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at h0
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at h1
  have ht : ((1/2:ℂ)*s*(s-1)) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) hs0) (sub_ne_zero.mpr hs1)
  have hU : {z : ℂ | 0 < z.re ∧ z.re < 1} ∈ 𝓝 s := by
    have hA : IsOpen {z : ℂ | (0:ℝ) < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hB : IsOpen {z : ℂ | z.re < (1:ℝ)} := isOpen_lt Complex.continuous_re continuous_const
    exact (hA.inter hB).mem_nhds ⟨h0,h1⟩
  have hEq : riemannZeta =ᶠ[𝓝 s] riemannXi * xiUndo := by
    filter_upwards [hU] with z hz
    have hz' : 0 < z.re ∧ z.re < 1 := hz
    have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz'
    have hz1 : z ≠ 1 := by rintro rfl; norm_num at hz'
    have hT : ((1/2:ℂ)*z*(z-1)) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (by norm_num) hz0) (sub_ne_zero.mpr hz1)
    rw [riemannZeta_def_of_ne_zero hz0,Pi.mul_apply,xi_factor hz0 hz1,xiUndo]
    field_simp
  have hg : AnalyticAt ℂ xiUndo s := by
    unfold xiUndo
    apply AnalyticAt.mul
    · have hA : AnalyticAt ℂ (fun w : ℂ => (1/2:ℂ)*w*(w-1)) s := by fun_prop
      exact hA.inv ht
    · exact differentiable_Gammaℝ_inv.analyticAt s
  have hgn : xiUndo s ≠ 0 := mul_ne_zero (inv_ne_zero ht)
    (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos h0))
  apply congrArg ENat.toNat
  rw [analyticOrderAt_congr hEq,analyticOrderAt_mul (xi_entire.analyticAt s) hg,
    hg.analyticOrderAt_eq_zero.mpr hgn,add_zero]

/-- The two principal poles are produced by the exact entire Xi factor, with
no contour sign choices. -/
theorem xi_logDeriv_right {s : ℂ} (hs : 1 < s.re) :
    logDeriv riemannXi s = logDeriv completedRiemannZeta s + s⁻¹ + (s-1)⁻¹ := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have hΛ : completedRiemannZeta s ≠ 0 := by
    have h := riemannZeta_ne_zero_of_one_lt_re hs
    rw [riemannZeta_def_of_ne_zero hs0] at h
    exact (div_ne_zero_iff.mp h).1
  let p (z : ℂ) := z*(z-1)
  let g (z : ℂ) := (1/2:ℂ)*(p z*completedRiemannZeta z)
  have hp : DifferentiableAt ℂ p s := by unfold p; fun_prop
  have hΛD := differentiableAt_completedZeta hs0 hs1
  have hp0 : p s ≠ 0 := mul_ne_zero hs0 (sub_ne_zero.mpr hs1)
  have he : riemannXi =ᶠ[𝓝 s] g := by
    have hU : {z : ℂ | 1 < z.re} ∈ 𝓝 s :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
    filter_upwards [hU] with z hz
    have hz' : 1 < z.re := hz
    have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz'
    have hz1 : z ≠ 1 := by rintro rfl; norm_num at hz'
    rw [xi_factor hz0 hz1]
    unfold g p
    ring
  have hlogEq : logDeriv riemannXi s = logDeriv g s := by
    rw [logDeriv_apply,logDeriv_apply,he.deriv_eq,he.eq_of_nhds]
  rw [hlogEq]
  unfold g
  rw [logDeriv_const_mul _ _ (by norm_num), logDeriv_fun_mul _ hp0 hΛ hp hΛD]
  have hP : logDeriv p s = s⁻¹+(s-1)⁻¹ := by
    have h1 : DifferentiableAt ℂ (fun x : ℂ => x-1) s := by fun_prop
    unfold p
    rw [logDeriv_fun_mul (f:=fun x : ℂ => x) (g:=fun x : ℂ => x-1) s hs0 (show s-1 ≠ 0 from sub_ne_zero.mpr hs1)
      differentiableAt_id h1,logDeriv_id',logDeriv_apply]
    have hD : deriv (fun x : ℂ => x-1) s = 1 := by
      exact ((hasDerivAt_id s).sub_const 1).deriv
    rw [hD,one_div,one_div]
  rw [hP]
  ring

end GBLinnikMajorAnalyticXiCore
#print axioms GBLinnikMajorAnalyticXiCore.xi_order_eq_zeta

#print axioms GBLinnikMajorAnalyticXiCore.xi_logDeriv_right

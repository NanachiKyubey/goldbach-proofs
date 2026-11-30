import GBLinnikMajorAnalyticContourArch
import GBLinnikMajorAnalyticXiRow

open Complex Filter Set
open scoped Topology
namespace GBLinnikMajorAnalyticContourXiArch
open GBLinnikMajorAnalyticXiCore GBLinnikMajorAnalyticXiRow XiZeros
open GBLinnikMajorAnalyticContourArch GBLinnikWeilRightDecomp

noncomputable section
set_option maxHeartbeats 2000000

def F₁ : ℂ → ℂ := DirichletCharacter.LFunctionTrivChar₁ 1
def Q₁ (s : ℂ) : ℂ := 2*s⁻¹*(Gammaℝ s)⁻¹

theorem F₁_entire : AnalyticOnNhd ℂ F₁ Set.univ :=
  (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).differentiableOn.analyticOnNhd isOpen_univ

theorem F₁_1 : F₁ 1 ≠ 0 := DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 1

lemma F₁_apply {s : ℂ} (hs : 0<s.re) (h1 : s≠1) : F₁ s = riemannXi s * Q₁ s := by
  have hs0 : s≠0 := by intro h; simp [h] at hs
  unfold F₁ Q₁
  rw [DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne h1,
    DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta h1, riemannZeta_def_of_ne_zero hs0,
    XiZeros.xi_eq_half_s_sm1_Lambda hs0 h1]
  simp only [Nat.primeFactors_one,Finset.prod_empty,one_mul]
  field_simp [hs0,Gammaℝ_ne_zero_of_re_pos hs]

theorem F₁_eq_near {s : ℂ} (hs : 0<s.re) (h1 : s≠1) :
    F₁ =ᶠ[𝓝 s] riemannXi*Q₁ := by
  have hh : {x:ℂ | 0<x.re} ∈ 𝓝 s := (isOpen_lt continuous_const continuous_re).mem_nhds hs
  have hh' : {x:ℂ | x≠1} ∈ 𝓝 s := isOpen_compl_singleton.mem_nhds h1
  filter_upwards [hh,hh'] with x hx hx'
  exact F₁_apply hx hx'

lemma Q₁_not_zero {s : ℂ} (hs : 0<s.re) : Q₁ s≠0 := by
  have hs0 : s≠0 := by intro h; simp [h] at hs
  unfold Q₁
  exact mul_ne_zero (mul_ne_zero (by norm_num) (inv_ne_zero hs0))
    (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hs))

theorem F₁_zero_iff {s : ℂ} (hs : 0<s.re) : F₁ s=0 ↔ riemannXi s=0 := by
  by_cases h1 : s=1
  · subst s
    exact iff_of_false F₁_1 xi_ne_zero_at_trivial_points.2
  · rw [F₁_apply hs h1,mul_eq_zero]
    exact or_iff_left (Q₁_not_zero hs)

theorem F₁_order {s : ℂ} (hs : 0<s.re) (h1 : s.re<1) :
    analyticOrderNatAt F₁ s = analyticOrderNatAt riemannZeta s := by
  have hs0 : s≠0 := by intro h; simp [h] at hs
  have hs1 : s≠1 := by intro h; simp [h] at h1
  have hg : AnalyticAt ℂ Q₁ s := by
    unfold Q₁
    exact ((analyticAt_const.mul (analyticAt_id.inv hs0)).mul (differentiable_Gammaℝ_inv.analyticAt s))
  have he := analyticOrderAt_congr (F₁_eq_near hs hs1)
  apply Eq.trans (congrArg ENat.toNat he)
  rw [analyticOrderAt_mul (xi_entire.analyticAt s) hg, hg.analyticOrderAt_eq_zero.mpr (Q₁_not_zero hs),
    add_zero]
  exact xi_order_eq_zeta hs h1

theorem F₁_log_eq {s : ℂ} (hs : 0<s.re) (hs1 : s≠1) (hne : riemannXi s≠0) :
    logDeriv F₁ s = logDeriv riemannXi s - (s⁻¹+logDeriv Gammaℝ s) := by
  have hs0 : s≠0 := by intro h; simp [h] at hs
  have hΓ : Gammaℝ s≠0 := Gammaℝ_ne_zero_of_re_pos hs
  have hΓD : DifferentiableAt ℂ Gammaℝ s := by
    have h := (differentiable_Gammaℝ_inv s).inv (inv_ne_zero hΓ)
    convert h using 1
    funext w
    simp [Pi.inv_apply]
  have hp : DifferentiableAt ℂ (fun z:ℂ => z*Gammaℝ z) s := differentiableAt_id.mul hΓD
  have hQ : Q₁ = (fun z : ℂ => 2/(z*Gammaℝ z)) := by
    funext z
    unfold Q₁
    simp [div_eq_mul_inv,mul_inv_rev]
    ring
  have hQd : DifferentiableAt ℂ Q₁ s := by
    rw [hQ]
    exact DifferentiableAt.div (differentiableAt_const (c:=(2:ℂ))) hp (mul_ne_zero hs0 hΓ)
  have he := (logDeriv_congr_nhds (F₁_eq_near hs hs1)).eq_of_nhds
  rw [he,show riemannXi*Q₁ = (fun x => riemannXi x*Q₁ x) by rfl,
    logDeriv_fun_mul s hne (Q₁_not_zero hs) (xi_entire s) hQd,hQ,
    logDeriv_fun_div (f:=fun _ : ℂ => (2:ℂ)) (g:=fun w : ℂ => w*Gammaℝ w) s
      (show (2:ℂ) ≠ 0 by norm_num) (show s*Gammaℝ s≠0 from mul_ne_zero hs0 hΓ)
      (differentiableAt_const (2:ℂ)) hp,
    logDeriv_const,show (fun x=> x*Gammaℝ x)=(fun x=> id x*Gammaℝ x) by rfl,
    logDeriv_fun_mul s (show id s≠0 from hs0) hΓ differentiableAt_id hΓD,
    logDeriv_id]
  simp only [Pi.zero_apply]
  ring

end
end GBLinnikMajorAnalyticContourXiArch
#print axioms GBLinnikMajorAnalyticContourXiArch.F₁_order
#print axioms GBLinnikMajorAnalyticContourXiArch.F₁_log_eq

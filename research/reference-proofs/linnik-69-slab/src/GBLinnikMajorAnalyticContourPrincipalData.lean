import GBLinnikMajorAnalyticContourXiArch
import GBLinnikMajorAnalyticPrincipalBudget
import GBLinnikMajorAnalyticContourZeroFamily

open Complex Set Filter
namespace GBLinnikMajorAnalyticContourPrincipalData
open XiZeros GBLinnikMajorAnalyticXiCore GBLinnikMajorAnalyticXiRow
open GBLinnikMajorAnalyticGlobalRow GBLinnikMajorAnalyticCompletedZeros
open GBLinnikMajorAnalyticRowsRepeated GBLinnikMajorAnalyticPrincipalBudget
open GBLinnikMajorAnalyticContourCanonical GBLinnikMajorAnalyticContourArch
open GBLinnikMajorAnalyticContourXiArch
noncomputable section

def chi : DirichletCharacter ℂ 1 := 1

theorem F₁_log_zeta {s : ℂ} (hs : s≠1) (hL : chi.LFunction s≠0) :
    logDeriv F₁ s = logDeriv chi.LFunction s + 1/(s-1) := by
  unfold F₁ chi at *
  simp only [logDeriv,Pi.div_apply]
  rw [DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one 1 hs,
    DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne hs]
  field_simp [sub_ne_zero.mpr hs,hL]

theorem principal_group_row (hGRH : rightNonvanishing) (t : ℝ) :
    HasSum (fun r : NontrivialZero => (analyticOrderNatAt riemannZeta r.val:ℝ)*(4/(4+(t-r.val.im)^2)))
       (2*(logDeriv riemannXi (point (5/2) t)).re) := by
  have h := xi_row hGRH (σ:=5/2) (by norm_num) t
  norm_num [lorentz] at h
  exact h

private lemma mult_pos (r : NontrivialZero) : 0 < analyticOrderNatAt riemannZeta r.val := by
  rw [← xi_order_eq_zeta r.property.2.1 r.property.2.2]
  exact (xiFamily).mult_pos r

theorem principal_unweighted (hGRH : rightNonvanishing) (t : ℝ) :
    Summable (fun i : NontrivialZero => 4/(4+(t-i.val.im)^2)) ∧
    (∑' i : NontrivialZero, 4/(4+(t-i.val.im)^2)) ≤ 4*(2+|t|) := by
  have hh := principal_group_row hGRH t
  have hg (r : NontrivialZero) : 4/(4+(t-r.val.im)^2) ≤
      (analyticOrderNatAt riemannZeta r.val:ℝ)*(4/(4+(t-r.val.im)^2)) := by
    have hM : (1:ℝ) ≤ analyticOrderNatAt riemannZeta r.val := by exact_mod_cast mult_pos r
    exact le_mul_of_one_le_left (by positivity) hM
  have hs := Summable.of_nonneg_of_le (fun _ => by positivity) hg hh.summable
  refine ⟨hs,?_⟩
  have h0 := xi_row_budget t
  have he := Real.log_le_sub_one_of_pos (show 0 < |t|+4 by positivity)
  unfold rowBudget at h0
  norm_num at h0
  calc
    _ ≤ _ := hs.tsum_le_tsum hg hh.summable
    _ = _ := hh.tsum_eq
    _ ≤ _ := by linarith only [h0,he,abs_nonneg t]

theorem principal_log_bound (hGRH : rightNonvanishing) :
    ∃ A : ℝ, 0≤A ∧ ∀ s : ℂ, (1/4:ℝ) ≤ s.re → s≠1 → ∀ d : ℝ, 0<d →
      (∀ r : NontrivialZero, d≤‖s-r.val‖) →
      ‖logDeriv F₁ s‖ ≤ A*(1+‖s‖+‖s‖^2/d) := by
  have hI (i : NontrivialZero) : ‖i.val‖^2 = 1/4 + i.val.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,xi_zero_re hGRH i]
    ring
  have hρ (i : NontrivialZero) : i.val ≠ 0 := by
    intro h
    have hv := xi_zero_re hGRH i
    norm_num [h] at hv
  have hS₀ := (principal_group_row hGRH 0).summable
  simp only [zero_sub,neg_sq] at hS₀
  have hS : Summable (fun i : NontrivialZero => (analyticOrderNatAt riemannXi i.val:ℝ)/‖i.val‖^2) := by
    refine Summable.of_nonneg_of_le (fun i => by positivity) ?_ (hS₀.mul_left 4)
    intro i
    rw [hI,xi_order_eq_zeta i.property.2.1 i.property.2.2]
    have hD : (1:ℝ)/(1/4+i.val.im^2) ≤ 4*(4/(4+i.val.im^2)) := by
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg i.val.im]
    convert mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α:=ℝ) (analyticOrderNatAt riemannZeta i.val)) using 1 <;> ring
  obtain ⟨A,B,hA,hB,hCan⟩ :=
    canonical_bound riemannXi (Subtype.val : NontrivialZero → ℂ) (fun r => analyticOrderNatAt riemannXi r.val)
      xi_canonical hS hρ
  let G := ‖Complex.log (Real.pi:ℂ)‖ + 36 + ‖digamma (1:ℂ)‖
  refine ⟨A+B+4+G,by unfold G; positivity,?_⟩
  intro s hs hs1 d hd hDist
  have hF : riemannXi s ≠ 0 := by
    intro h
    obtain ⟨r,hr⟩ := (xi_zeros_are_nontrivial_zeros s).1 h
    have hh := hDist r
    rw [hr,sub_self,norm_zero] at hh
    exact hd.not_ge hh
  have hh := hCan s hF d hd hDist
  have hg := gammaFactor_growth chi hs
  have hΓ : chi.gammaFactor = Gammaℝ := by
    have hEven : chi.Even := by
      change (1 : DirichletCharacter ℂ 1) (-1) = 1
      rw [Subsingleton.elim (-1 : ZMod 1) 1, map_one]
    exact funext hEven.gammaFactor_def
  rw [hΓ] at hg
  have hInv : ‖s⁻¹‖≤4 := by
    rw [norm_inv,inv_le_iff_one_le_mul₀ (by linarith [Complex.re_le_norm s])]
    linarith [Complex.re_le_norm s]
  have hL := F₁_log_eq (by linarith : 0<s.re) hs1 hF
  have he : ‖logDeriv F₁ s‖ ≤ ‖logDeriv riemannXi s‖ + ‖s⁻¹‖ + ‖logDeriv Gammaℝ s‖ := by
    rw [hL]
    exact (norm_sub_le _ _).trans ((add_le_add le_rfl (norm_add_le _ _)).trans_eq (by ring))
  have hn := norm_nonneg s
  have hx : 0≤‖s‖^2/d := by positivity
  have hG : 0≤G := by unfold G; positivity
  have hg' : ‖logDeriv Gammaℝ s‖ ≤ G*(1+‖s‖) := hg
  have hb : ‖s‖*(1+‖s‖/d) = ‖s‖+‖s‖^2/d := by ring
  rw [hb] at hh
  nlinarith only [he,hh,hg',hInv,mul_nonneg hA hn,mul_nonneg hA hx,mul_nonneg hB hx,
    mul_nonneg hG hx,hB,hn,hx]

end
end GBLinnikMajorAnalyticContourPrincipalData
#print axioms GBLinnikMajorAnalyticContourPrincipalData.principal_log_bound

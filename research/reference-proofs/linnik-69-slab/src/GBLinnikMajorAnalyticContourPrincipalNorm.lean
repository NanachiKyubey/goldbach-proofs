import GBLinnikMajorAnalyticContourPrincipal
import GBLinnikMajorAnalyticContourLeftNorm

open Complex
namespace GBLinnikMajorAnalyticContourPrincipalNorm
open GBLinnikMajorAnalyticContourLeftNorm GBLinnikMajorAnalyticContourActualResolvent
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticGlobalRow
open GBLinnikMajorAnalyticContourXiArch GBLinnikMajorAnalyticXiCore GBLinnikMajorAnalyticXiRow XiZeros
open GBLinnikMajorAnalyticContourPrincipalData GBLinnikMajorAnalyticContourPrincipal
open GBLinnikMajorAnalyticRowsRepeated

noncomputable section
set_option maxHeartbeats 3000000

lemma inverse_bound_re {u : ℂ} {a : ℝ} (ha : 0<a) (hu : a≤|u.re|) :
    ‖u⁻¹‖ ≤ 1/a := by
  rw [norm_inv,one_div]
  exact inv_anti₀ ha (hu.trans (Complex.abs_re_le_norm u))

theorem principal_left_norm (hGRH : rightNonvanishing) (t : ℝ) :
    ‖G₁ (point (1/4) t)‖ ≤ (9/2:ℝ)*(rowBudget 1 t+32/15)+13 := by
  let l := point (1/4) t
  let r := point (5/2) t
  have hl : l.re=1/4 := point_re _ _
  have hr : r.re=5/2 := point_re _ _
  have hs1 (u : ℂ) (hu : u.re≠1) : u≠1 := by
    intro h
    apply hu
    simp [h]
  have hln : l≠1 := hs1 l (by rw [hl]; norm_num)
  have hrn : r≠1 := hs1 r (by rw [hr]; norm_num)
  have hx {u : ℂ} (hu : u.re≠1/2) : riemannXi u≠0 := by
    intro h
    obtain ⟨p,hp⟩ := (xi_zeros_are_nontrivial_zeros u).1 h
    apply hu
    rw [hp]
    exact xi_zero_re hGRH p
  have hL (u : ℂ) (hu : 0<u.re) (h1 : u≠1) (hN : riemannXi u≠0) :
      G₁ u = -logDeriv riemannXi u+u⁻¹+logDeriv Gammaℝ u+1/(u-1) := by
    unfold G₁
    rw [F₁_log_eq hu h1 hN]
    ring
  have nL := hL l (by rw [hl]; norm_num) hln (hx (by rw [hl]; norm_num))
  have nR := hL r (by rw [hr]; norm_num) hrn (hx (by rw [hr]; norm_num))
  have hΓ : chi.gammaFactor = Gammaℝ := by
    have hEven : chi.Even := by
      change (1 : DirichletCharacter ℂ 1) (-1) = 1
      rw [Subsingleton.elim (-1 : ZMod 1) 1,map_one]
    exact funext hEven.gammaFactor_def
  have hg := gamma_factor_difference chi t
  rw [hΓ, norm_sub_rev] at hg
  have hRz : chi.LFunction r≠0 := chi.LFunction_ne_zero_of_one_le_re
    (Or.inr hrn) (by rw [hr]; norm_num)
  have hRight : G₁ r = -logDeriv chi.LFunction r := by
    unfold G₁
    rw [F₁_log_zeta hrn hRz]
    abel
  have he := GBLinnikWeilEulerBound.norm_right_le chi t
  rw [neg_div] at he
  change ‖-logDeriv chi.LFunction r‖≤(3/4:ℝ) at he
  have hΓδ : ‖logDeriv Gammaℝ l-logDeriv Gammaℝ r‖≤5 := hg
  have hξδ := principal_difference hGRH t
  have hP₁ : ‖l⁻¹-r⁻¹‖≤(22/5:ℝ) := by
    have hlb := inverse_bound_re (u:=l) (a:=1/4) (by norm_num) (by rw [hl]; norm_num)
    have hrb := inverse_bound_re (u:=r) (a:=5/2) (by norm_num) (by rw [hr]; norm_num)
    have hh := add_le_add hlb hrb
    norm_num at hh
    exact (norm_sub_le (l⁻¹) (r⁻¹)).trans (by simpa only [norm_inv] using hh)
  have hP₂ : ‖(1:ℂ)/(l-1)-1/(r-1)‖≤2 := by
    have hlb := inverse_bound_re (u:=l-1) (a:=3/4) (by norm_num) (by rw [sub_re,one_re,hl]; norm_num)
    have hrb := inverse_bound_re (u:=r-1) (a:=3/2) (by norm_num) (by rw [sub_re,one_re,hr]; norm_num)
    have hh := add_le_add hlb hrb
    norm_num at hh
    have hh' : ‖(l-1)⁻¹‖+‖(r-1)⁻¹‖ ≤ 2 := by simpa only [norm_inv] using hh
    simpa only [one_div] using (norm_sub_le ((l-1)⁻¹) ((r-1)⁻¹)).trans hh'
  let A := -(logDeriv riemannXi l-logDeriv riemannXi r)
  let B := logDeriv Gammaℝ l-logDeriv Gammaℝ r
  let C := l⁻¹-r⁻¹
  let D := (1:ℂ)/(l-1)-1/(r-1)
  have hA : ‖A‖≤(9/2:ℝ)*(rowBudget 1 t+32/15) := by
    unfold A
    rwa [norm_neg]
  have heq : G₁ l = A+B+C+D+G₁ r := by
    rw [nL,nR]
    unfold A B C D
    ring
  have hGRight : ‖G₁ r‖ ≤ (3/4:ℝ) := by rw [hRight]; exact he
  rw [heq]
  calc
    _ ≤ ‖A+B+C+D‖+‖G₁ r‖ := norm_add_le _ _
    _ ≤ ‖A+B+C‖+‖D‖+‖G₁ r‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ‖A+B‖+‖C‖+‖D‖+‖G₁ r‖ := add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
    _ ≤ ‖A‖+‖B‖+‖C‖+‖D‖+‖G₁ r‖ := add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl
    _ ≤ (9/2:ℝ)*(rowBudget 1 t+32/15)+5+22/5+2+3/4 :=
      add_le_add (add_le_add (add_le_add (add_le_add hA hΓδ) hP₁) hP₂) hGRight
    _ ≤ _ := by linarith

end
end GBLinnikMajorAnalyticContourPrincipalNorm
#print axioms GBLinnikMajorAnalyticContourPrincipalNorm.principal_left_norm

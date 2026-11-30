import GBLinnikSelbergHorizontalActualResolvent
import GBLinnikSelbergHorizontalGamma
import GBLinnikMajorAnalyticContourPrincipalNorm

open Complex Set
noncomputable section
namespace GBLinnikSelbergHorizontalActual
open GBLinnikMajorAnalyticGlobalRow GBLinnikMajorAnalyticContourLeftNorm
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticCompletedZeros.Primitive
open GBLinnikMajorAnalyticRowsRepeated GBLinnikMajorAnalyticHadamardInputs
open GBLinnikSelbergHorizontalActualResolvent
open GBLinnikMajorAnalyticXiCore GBLinnikMajorAnalyticXiRow XiZeros
open GBLinnikMajorAnalyticContourXiArch GBLinnikMajorAnalyticContourPrincipalData
open GBLinnikMajorAnalyticContourPrincipal GBLinnikMajorAnalyticContourPrincipalNorm
open GBLinnikSelbergHorizontalGamma (gamma_factor_difference)
open GBLinnikMajorAnalyticContourArch GBLinnikWeilRightDecomp
set_option maxHeartbeats 1600000

theorem nonprincipal_left_norm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) (hGRH : rightNonvanishing) (σ t d : ℝ) (hs : σ∈Icc (1/4:ℝ) 2)
    (hd : 0<d) (hd1 : d≤1) (hg : ∀ r : zeros χ, d≤|t-r.val.im|) :
    ‖logDeriv χ.LFunction (point σ t)‖ ≤ (3/d:ℝ)*rowBudget q t + 27/4 := by
  let l := point σ t
  let r := point (5/2) t
  have hl : 0<l.re := by unfold l; rw [point_re]; linarith [hs.1]
  have hr : 1<r.re := by unfold r; rw [point_re]; norm_num
  have hN : χ.completedLFunction l ≠ 0 := by
    intro h
    have hF : completion χ l = 0 := by simp [completion,h]
    have he := hg ⟨l,hF⟩
    change d ≤ |t-l.im| at he
    simp [l,point,mul_im] at he
    linarith
  have e₁ := log_deriv_normalized_nonzero χ hχ hl hN
  have e₂ := log_deriv_normalized_right χ hχ hr
  have hq : logDeriv χ.LFunction l =
      (logDeriv (completion χ) l-logDeriv (completion χ) r)+
        (logDeriv χ.gammaFactor r-logDeriv χ.gammaFactor l)+logDeriv χ.LFunction r := by
    rw [e₁,e₂]
    ring
  rw [hq]
  have h1 := nonprincipal_difference χ hχ hp hGRH σ t d hs hd hd1 hg
  have h2 := gamma_factor_difference χ σ t hs
  have h3 := GBLinnikWeilEulerBound.norm_right_le χ t
  rw [neg_div,norm_neg] at h3
  change ‖logDeriv χ.LFunction r‖ ≤ (3/4:ℝ) at h3
  let A := logDeriv (completion χ) l-logDeriv (completion χ) r
  let B := logDeriv χ.gammaFactor r-logDeriv χ.gammaFactor l
  let C := logDeriv χ.LFunction r
  change ‖A+B+C‖ ≤ (3/d:ℝ)*rowBudget q t+27/4
  calc
    _ ≤ ‖A+B‖+‖C‖ := norm_add_le _ _
    _ ≤ ‖A‖+‖B‖+‖C‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (3/d:ℝ)*rowBudget q t+6+3/4 := add_le_add (add_le_add h1 h2) h3
    _ = _ := by ring


theorem principal_left_norm (hGRH : rightNonvanishing) (σ t d : ℝ) (hs : σ∈Icc (1/4:ℝ) 2) (ht : 1≤|t|)
    (hd : 0<d) (hd1 : d≤1) (hg : ∀ r : NontrivialZero, d≤|t-r.val.im|) :
    ‖G₁ (point σ t)‖ ≤ (3/d:ℝ)*(rowBudget 1 t+32/15)+14 := by
  let l := point σ t
  let r := point (5/2) t
  have hl : l.re=σ := point_re _ _
  have hr : r.re=5/2 := point_re _ _
  have hs1 (u : ℂ) (hu : u.re≠1) : u≠1 := by
    intro h
    apply hu
    simp [h]
  have hlIm : l.im=t := by simp [l,point,mul_im]
  have hln : l≠1 := by
    intro h
    rw [h,one_im] at hlIm
    rw [← hlIm,abs_zero] at ht
    norm_num at ht
  have hrn : r≠1 := hs1 r (by rw [hr]; norm_num)
  have hLeft : riemannXi l≠0 := by
    intro h
    obtain ⟨p,hp⟩ := (xi_zeros_are_nontrivial_zeros l).1 h
    have he := hg p
    rw [← hp,hlIm,sub_self,abs_zero] at he
    linarith
  have hRight : riemannXi r≠0 := by
    intro h
    obtain ⟨p,hp⟩ := (xi_zeros_are_nontrivial_zeros r).1 h
    have he := xi_zero_re hGRH p
    rw [← hp,hr] at he
    norm_num at he
  have hL (u : ℂ) (hu : 0<u.re) (h1 : u≠1) (hN : riemannXi u≠0) :
      G₁ u = -logDeriv riemannXi u+u⁻¹+logDeriv Gammaℝ u+1/(u-1) := by
    unfold G₁
    rw [F₁_log_eq hu h1 hN]
    ring
  have nL := hL l (by rw [hl]; linarith [hs.1]) hln hLeft
  have nR := hL r (by rw [hr]; norm_num) hrn hRight
  have hΓ : chi.gammaFactor = Gammaℝ := by
    have hEven : chi.Even := by
      change (1 : DirichletCharacter ℂ 1) (-1) = 1
      rw [Subsingleton.elim (-1 : ZMod 1) 1,map_one]
    exact funext hEven.gammaFactor_def
  have hgamma := gamma_factor_difference chi σ t hs
  rw [hΓ, norm_sub_rev] at hgamma
  have hRz : chi.LFunction r≠0 := chi.LFunction_ne_zero_of_one_le_re
    (Or.inr hrn) (by rw [hr]; norm_num)
  have hRight : G₁ r = -logDeriv chi.LFunction r := by
    unfold G₁
    rw [F₁_log_zeta hrn hRz]
    abel
  have he := GBLinnikWeilEulerBound.norm_right_le chi t
  rw [neg_div] at he
  change ‖-logDeriv chi.LFunction r‖≤(3/4:ℝ) at he
  have hΓδ : ‖logDeriv Gammaℝ l-logDeriv Gammaℝ r‖≤6 := hgamma
  have hξδ := principal_difference hGRH σ t d hs hd hd1 hg
  have hP₁ : ‖l⁻¹-r⁻¹‖≤(22/5:ℝ) := by
    have hlb := inverse_bound_re (u:=l) (a:=1/4) (by norm_num) (by rw [hl,abs_of_nonneg (by linarith [hs.1])]; exact hs.1)
    have hrb := inverse_bound_re (u:=r) (a:=5/2) (by norm_num) (by rw [hr]; norm_num)
    have hh := add_le_add hlb hrb
    norm_num at hh
    exact (norm_sub_le (l⁻¹) (r⁻¹)).trans (by simp only [norm_inv]; linarith [hh])
  have hP₂ : ‖(1:ℂ)/(l-1)-1/(r-1)‖≤2 := by
    have hlb : ‖(l-1)⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ (ht.trans (by simpa [sub_im,hlIm] using abs_im_le_norm (l-1)))
    have hrb := inverse_bound_re (u:=r-1) (a:=3/2) (by norm_num) (by rw [sub_re,one_re,hr]; norm_num)
    have hh := add_le_add hlb hrb
    norm_num at hh
    have hh' : ‖(l-1)⁻¹‖+‖(r-1)⁻¹‖ ≤ 2 := by simp only [norm_inv]; linarith [hh]
    simpa only [one_div] using (norm_sub_le ((l-1)⁻¹) ((r-1)⁻¹)).trans hh'
  let A := -(logDeriv riemannXi l-logDeriv riemannXi r)
  let B := logDeriv Gammaℝ l-logDeriv Gammaℝ r
  let C := l⁻¹-r⁻¹
  let D := (1:ℂ)/(l-1)-1/(r-1)
  have hA : ‖A‖≤(3/d:ℝ)*(rowBudget 1 t+32/15) := by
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
    _ ≤ (3/d:ℝ)*(rowBudget 1 t+32/15)+6+22/5+2+3/4 :=
      add_le_add (add_le_add (add_le_add (add_le_add hA hΓδ) hP₁) hP₂) hGRight
    _ ≤ _ := by linarith


end GBLinnikSelbergHorizontalActual
#print axioms GBLinnikSelbergHorizontalActual.nonprincipal_left_norm
#print axioms GBLinnikSelbergHorizontalActual.principal_left_norm

import GBLinnikMajorAnalyticContourDigammaDiff
import Mathlib.Analysis.Real.Pi.Bounds

open Complex
namespace GBLinnikMajorAnalyticContourLeftNorm
open GBLinnikMajorAnalyticGlobalRow GBLinnikMajorAnalyticContourActualResolvent
open GBLinnikMajorAnalyticContourDigammaDiff GBLinnikMajorAnalyticContourArch
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticCompletedZeros.Primitive
open GBLinnikMajorAnalyticHadamardInputs GBLinnikMajorAnalyticRowsRepeated
open GBLinnikWeilRightDecomp
noncomputable section
set_option maxHeartbeats 1500000

lemma point_re (σ t : ℝ) : (point σ t).re=σ := by simp [point,Complex.mul_re]

/-- Exact uniform archimedean correction between the two vertical lines. -/
lemma gamma_factor_difference {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖logDeriv χ.gammaFactor (point (5/2) t)-logDeriv χ.gammaFactor (point (1/4) t)‖ ≤ 5 := by
  classical
  let P : ℂ := if χ.Even then 0 else 1
  let w := (point (1/4) t+P)/2
  let u := (point (5/2) t+P)/2
  have hP : 0≤P.re := by unfold P; split_ifs <;> norm_num
  have he : u=w+((9/8:ℝ):ℂ) := by
    unfold u w point
    push_cast
    ring
  have hw : (1/8:ℝ)≤w.re := by
    dsimp [w]
    rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,div_ofReal_re,add_re,point_re]
    linarith
  have h := digamma_increment_bound (s:=w) (a:=1/8) (δ:=9/8) (by norm_num) hw (by norm_num)
  rw [← he] at h
  have hB : (9/8:ℝ)*(1/((1/8)*(1/8+9/8))+Real.pi^2/6) ≤ 10 := by
    norm_num
    have hπ := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2
    linarith
  rw [logDeriv_gammaFactor_eq_digamma (GBLinnikWeilRightDecomp.gamma_nonzero χ (by rw [point_re]; norm_num)),
    logDeriv_gammaFactor_eq_digamma (GBLinnikWeilRightDecomp.gamma_nonzero χ (by rw [point_re]; norm_num))]
  change ‖(-Complex.log (Real.pi:ℂ)+digamma u)/2-(-Complex.log (Real.pi:ℂ)+digamma w)/2‖ ≤ 5
  rw [← sub_div,norm_div,norm_ofNat]
  have heq : -Complex.log (Real.pi:ℂ)+digamma u-
      (-Complex.log (Real.pi:ℂ)+digamma w) = digamma u-digamma w := by ring
  rw [heq]
  linarith [(h.trans hB)]

theorem nonprincipal_left_norm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) (hGRH : rightNonvanishing) (t : ℝ) :
    ‖logDeriv χ.LFunction (point (1/4) t)‖ ≤ (9/2:ℝ)*rowBudget q t + 23/4 := by
  let l := point (1/4) t
  let r := point (5/2) t
  have hl : 0<l.re := by unfold l; rw [point_re]; norm_num
  have hr : 1<r.re := by unfold r; rw [point_re]; norm_num
  have hN : χ.completedLFunction l ≠ 0 := by
    intro h
    have hF : completion χ l = 0 := by simp [completion,h]
    have hz := GBLinnikMajorAnalyticHadamardInputs.zero_re χ hχ hp hGRH ⟨l,hF⟩
    change l.re = 1/2 at hz
    unfold l at hz
    rw [point_re] at hz
    norm_num at hz
  have e₁ := log_deriv_normalized_nonzero χ hχ hl hN
  have e₂ := log_deriv_normalized_right χ hχ hr
  have hq : logDeriv χ.LFunction l =
      (logDeriv (completion χ) l-logDeriv (completion χ) r)+
        (logDeriv χ.gammaFactor r-logDeriv χ.gammaFactor l)+logDeriv χ.LFunction r := by
    rw [e₁,e₂]
    ring
  rw [hq]
  have h1 := nonprincipal_difference χ hχ hp hGRH t
  have h2 := gamma_factor_difference χ t
  have h3 := GBLinnikWeilEulerBound.norm_right_le χ t
  rw [neg_div,norm_neg] at h3
  change ‖logDeriv χ.LFunction r‖ ≤ (3/4:ℝ) at h3
  let A := logDeriv (completion χ) l-logDeriv (completion χ) r
  let B := logDeriv χ.gammaFactor r-logDeriv χ.gammaFactor l
  let C := logDeriv χ.LFunction r
  change ‖A+B+C‖ ≤ (9/2:ℝ)*rowBudget q t+23/4
  calc
    _ ≤ ‖A+B‖+‖C‖ := norm_add_le _ _
    _ ≤ ‖A‖+‖B‖+‖C‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (9/2:ℝ)*rowBudget q t+5+3/4 := add_le_add (add_le_add h1 h2) h3
    _ = _ := by ring

end
end GBLinnikMajorAnalyticContourLeftNorm
#print axioms GBLinnikMajorAnalyticContourLeftNorm.nonprincipal_left_norm

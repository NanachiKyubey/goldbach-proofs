import GBLinnikWeilEulerBound
import Mathlib.Analysis.Calculus.ContDiff.Deriv

open Complex Filter MeasureTheory
open scoped Topology
namespace GBLinnikWeilEulerL1
open GBLinnikWeilDirichletPrime

noncomputable def E {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  logDeriv χ.LFunction (s (5/2) t)

lemma continuous_E_all {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Continuous (E χ) := by
  let U : Set ℂ := {w | 1 < w.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hD : DifferentiableOn ℂ χ.LFunction U := by
    intro w hw
    have hw' : 1 < w.re := hw
    have hn : w ≠ 1 := by rintro rfl; norm_num at hw'
    exact (χ.differentiableAt_LFunction w (Or.inl hn)).differentiableWithinAt
  have hA := hD.analyticOnNhd hU
  have hp : Continuous (s (5/2)) := by unfold s; fun_prop
  have hm (t : ℝ) : s (5/2) t ∈ U := by
    change 1 < (s (5/2) t).re
    rw [re_s]; norm_num
  have hn (t : ℝ) : χ.LFunction (s (5/2) t) ≠ 0 := by
    have hs : 1 < (s (5/2) t).re := hm t
    rw [χ.LFunction_eq_LSeries hs]
    exact χ.LSeries_ne_zero_of_one_lt_re hs
  unfold E
  simp only [logDeriv_apply]
  exact (continuousOn_univ.mp (hA.deriv.continuousOn.comp hp.continuousOn (fun t _ => hm t))).div
    (continuousOn_univ.mp (hD.continuousOn.comp hp.continuousOn (fun t _ => hm t))) hn

lemma continuous_E {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (_hχ : χ ≠ 1) :
    Continuous (E χ) := continuous_E_all χ

lemma norm_E {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖E χ t‖ ≤ (3/4:ℝ) := by
  have h := GBLinnikWeilEulerBound.norm_right_le χ t
  rw [neg_div, norm_neg] at h
  exact h

lemma E_integrable_all {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (J : ℝ → ℂ) (hJ : Integrable J) :
      Integrable (fun t => J t * E χ t) := by
  refine (hJ.norm.mul_const (3/4:ℝ)).mono' (hJ.aestronglyMeasurable.mul
    (continuous_E_all χ).aestronglyMeasurable) ?_
  filter_upwards [] with t
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_E χ t) (norm_nonneg _)

lemma re_E_integrable_all {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (J : ℝ → ℂ) (hJ : Integrable J) :
      Integrable (fun t => J t * ((E χ t).re:ℂ)) := by
  refine (hJ.norm.mul_const (3/4:ℝ)).mono' (hJ.aestronglyMeasurable.mul
    ((Complex.continuous_ofReal.comp (Complex.continuous_re.comp (continuous_E_all χ))).aestronglyMeasurable)) ?_
  filter_upwards [] with t
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (norm_E χ t)) (norm_nonneg _)

lemma integral_re_E_all {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (J : ℝ → ℂ) (hJ : Integrable J) (hJR : ∀ t, ((J t).re:ℂ) = J t) :
    (∫ t, J t * ((E χ t).re:ℂ)) =
      ((∫ t, J t * E χ t).re : ℂ) := by
  have hi := E_integrable_all χ J hJ
  have hri : (∫ t, (J t * E χ t).re) = (∫ t, J t * E χ t).re := integral_re hi
  have hcast : (∫ t, ((J t * E χ t).re : ℂ)) =
      Complex.ofReal (∫ t, (J t * E χ t).re) :=
    Complex.ofRealCLM.integral_comp_comm hi.re
  rw [← hri, ← hcast]
  apply integral_congr_ae
  filter_upwards [] with t
  have hh : (J t * E χ t).re = (J t).re * (E χ t).re := by
    nth_rewrite 1 [← hJR t]
    rw [mul_comm]; exact Complex.re_mul_ofReal _ _ |>.trans (mul_comm _ _)
  rw [hh, Complex.ofReal_mul, hJR]

lemma E_integrable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (_hχ : χ ≠ 1)
    (J : ℝ → ℂ) (hJ : Integrable J) : Integrable (fun t => J t * E χ t) :=
  E_integrable_all χ J hJ

lemma re_E_integrable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (_hχ : χ ≠ 1)
    (J : ℝ → ℂ) (hJ : Integrable J) : Integrable (fun t => J t * ((E χ t).re:ℂ)) :=
  re_E_integrable_all χ J hJ

lemma integral_re_E {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (_hχ : χ ≠ 1)
    (J : ℝ → ℂ) (hJ : Integrable J) (hJR : ∀ t, ((J t).re:ℂ) = J t) :
    (∫ t, J t * ((E χ t).re:ℂ)) = ((∫ t, J t * E χ t).re : ℂ) :=
  integral_re_E_all χ J hJ hJR

#print axioms integral_re_E
end GBLinnikWeilEulerL1

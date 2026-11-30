import GBLinnikSelbergMellinPrime
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

open Complex MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace GBLinnikSelbergMellinAnalytic
open GBLinnikSelbergMellinIBP GBLinnikSelbergQuarterKernel

private lemma log_mul_le_one {u : ℝ} (hu : 0<u) (hv : u≤1) :
    |Real.log u| * u ≤ 1 := by
  have hle := Real.log_nonpos hu.le hv
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
  rw [Real.log_inv] at h
  rw [abs_of_nonpos hle]
  calc
    _ ≤ (u⁻¹-1)*u := mul_le_mul_of_nonneg_right h hu.le
    _ = 1-u := by field_simp
    _ ≤ _ := by linarith

theorem mellin_analytic {δ : ℝ} (hδ₀ : 0≤δ) (hδ₁ : δ≤1) :
    AnalyticOnNhd ℂ (mellin δ) {z | 0<z.re} := by
  have hsO : IsOpen {z : ℂ | 0<z.re} := isOpen_lt continuous_const Complex.continuous_re
  apply DifferentiableOn.analyticOnNhd _ hsO
  intro z hz
  have hz' : 0<z.re := hz
  have hb : 0≤1-δ := by linarith
  let F (z : ℂ) (u : ℝ) : ℂ := f2 δ u * pw (z+1) u
  let F' (z : ℂ) (u : ℝ) : ℂ := f2 δ u * (Complex.log (u:ℂ) * pw (z+1) u)
  have hF (z : ℂ) : ContinuousOn (F z) (Ioc 0 (1-δ)) := by
    apply continuousOn_of_forall_continuousAt
    intro u hu
    have hf : Continuous (f2 δ) := by unfold f2; fun_prop
    exact hf.continuousAt.mul (continuousAt_ofReal_cpow_const u (z+1) (.inr hu.1.ne'))
  have hF' (z : ℂ) : ContinuousOn (F' z) (Ioc 0 (1-δ)) := by
    apply continuousOn_of_forall_continuousAt
    intro u hu
    have hf : Continuous (f2 δ) := by unfold f2; fun_prop
    have hl : ContinuousAt (fun t : ℝ => Complex.log (t:ℂ)) u := by
      have hh : ContinuousAt Complex.log (u:ℂ) := continuousAt_clog (Or.inl (by simpa using hu.1))
      exact hh.comp (f:=fun t : ℝ => (t:ℂ)) (continuous_ofReal.continuousAt (x:=u))
    exact hf.continuousAt.mul (hl.mul (continuousAt_ofReal_cpow_const u (z+1) (.inr hu.1.ne')))
  have hI : IntervalIntegrable (F z) volume 0 (1-δ) := by
    have hf : Continuous (f2 δ) := by unfold f2; fun_prop
    have hs : -1 < (z+1).re := by simp [add_re]; linarith
    exact (intervalIntegral.intervalIntegrable_cpow' hs).continuousOn_mul hf.continuousOn
  have hderiv (u : ℝ) (hu : u ∈ Ioc 0 (1-δ)) (w : ℂ) :
      HasDerivAt (fun w => F w u) (F' w u) w := by
    have hd := (hasStrictDerivAt_const_cpow (y:=w+1) (x:=(u:ℂ))
      (Or.inl (ofReal_ne_zero.mpr hu.1.ne'))).hasDerivAt
    convert ((hd.comp w ((hasDerivAt_id w).add_const 1)).const_mul (f2 δ u)) using 1 <;> simp [F,F',pw,mul_comm (Complex.log (u:ℂ))]
  have hbound (u : ℝ) (hu : u ∈ Ioc 0 (1-δ)) (w : ℂ) (hw : 0<w.re) :
      ‖F' w u‖ ≤ 6*Real.pi^2 := by
    have hv : u≤1 := by linarith [hu.2,hδ₀]
    have hpow : u^(w+1).re ≤ u := by
      conv_rhs => rw [← Real.rpow_one u]
      exact Real.rpow_le_rpow_of_exponent_ge hu.1 hv (by rw [add_re,one_re]; linarith)
    change ‖f2 δ u * (Complex.log (u:ℂ) * pw (w+1) u)‖ ≤ _
    rw [norm_mul,norm_mul,← Complex.ofReal_log hu.1.le, Complex.norm_real,Real.norm_eq_abs,
      pw,Complex.norm_cpow_eq_rpow_re_of_pos hu.1]
    have h := (mul_le_mul_of_nonneg_left hpow (abs_nonneg (Real.log u))).trans (log_mul_le_one hu.1 hv)
    exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans (by simpa using norm_f2_le δ u)
  have H := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=volume) (a:=0) (b:=1-δ) (F:=F) (F':=F') (x₀:=z)
    (s:={w : ℂ | 0<w.re}) (bound:=fun _ => (6*Real.pi^2:ℝ)) (hsO.mem_nhds hz)
    (Eventually.of_forall fun w => by rw [uIoc_of_le hb]; exact (hF w).aestronglyMeasurable measurableSet_Ioc)
    hI (by rw [uIoc_of_le hb]; exact (hF' z).aestronglyMeasurable measurableSet_Ioc)
    (Eventually.of_forall fun u hu w hw => hbound u (uIoc_of_le hb ▸ hu) w hw)
    (continuous_const.intervalIntegrable _ _)
    (Eventually.of_forall fun u hu w _ => hderiv u (uIoc_of_le hb ▸ hu) w)
  have hZ : z≠0 := by rintro rfl; simp at hz'
  have hZ' : z+1≠0 := by
    intro h; have hh := congrArg Complex.re h; simp [add_re] at hh; linarith
  have heq : EqOn (mellin δ) (fun w => (∫ u in (0:ℝ)..(1-δ), F w u) / (w*(w+1)))
      {w : ℂ | 0<w.re} := by
    intro w (hw : 0<w.re)
    have h1 : w≠0 := by rintro rfl; simp at hw
    have h2 : w+1≠0 := by intro h; have hh := congrArg Complex.re h; simp [add_re] at hh; linarith
    apply (eq_div_iff (mul_ne_zero h1 h2)).mpr
    rw [mul_comm]
    exact two_ibp hδ₁ hw
  refine ((((H.2.differentiableAt).div (differentiableAt_id.mul (differentiableAt_id.add_const _))
    (mul_ne_zero hZ hZ')).differentiableWithinAt).congr heq ?_)
  exact heq hz
end GBLinnikSelbergMellinAnalytic
#print axioms GBLinnikSelbergMellinAnalytic.mellin_analytic

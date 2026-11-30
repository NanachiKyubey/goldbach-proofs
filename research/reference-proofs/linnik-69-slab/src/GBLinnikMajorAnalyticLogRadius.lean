import GBLinnikMajorAnalyticLogAngle
import GBLinnikLaplaceParameter

open Complex
namespace GBLinnikMajorAnalyticLogRadius
open GBLinnikLaplaceParameter GBLinnikMajorAnalyticLogAngle

noncomputable def U (δ v : ℝ) : ℝ := 2*Real.pi*(δ+v)/(6/5)

theorem im_z (N : ℕ) (δ v : ℝ) :
    (z N δ v).im = -(2*Real.pi*(δ+v))/N := by
  unfold z
  rw [← Complex.ofReal_natCast]
  simp [Complex.mul_re,Complex.mul_im]

theorem norm_z_eq (N : ℕ) (δ v : ℝ) :
    ‖z N δ v‖ = (6/5:ℝ)/N * Real.sqrt (1+(U δ v)^2) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [Complex.sq_norm,Complex.normSq_apply,re_z,im_z,mul_pow,Real.sq_sqrt (by positivity)]
  unfold U
  ring

theorem z_re_div_norm (N : ℕ) (hN : 0 < N) (δ v : ℝ) :
    (z N δ v).re / ‖z N δ v‖ = (Real.sqrt (1+(U δ v)^2))⁻¹ := by
  rw [re_z,norm_z_eq]
  have ha : 0 < (6/5:ℝ)/N := by positivity
  have hb : 0 < Real.sqrt (1+(U δ v)^2) := Real.sqrt_pos.2 (by positivity)
  field_simp

theorem abs_z_arg (N : ℕ) (hN : 0 < N) (δ v : ℝ) :
    |(z N δ v).arg| = theta (Real.log (Real.sqrt (1+(U δ v)^2))) := by
  have hN' : z N δ v ≠ 0 := by
    intro h
    have hh := re_z_pos hN δ v
    simp [h] at hh
  have hθ : theta (Real.log (Real.sqrt (1+(U δ v)^2))) =
      Real.arccos ((Real.sqrt (1+(U δ v)^2))⁻¹) := by
    unfold theta
    have hsq : 0 < Real.sqrt (1+(U δ v)^2) := Real.sqrt_pos.2 (by positivity)
    rw [two_mul, Real.exp_add, Real.exp_log hsq, ← sq, Real.sq_sqrt (by positivity)]
    ring_nf
    rw [← sq_abs (U δ v), Real.sqrt_sq (abs_nonneg _), Real.arctan_eq_arccos (abs_nonneg _)]
  rw [hθ,← z_re_div_norm N hN]
  by_cases h : 0 ≤ (z N δ v).im
  · rw [abs_of_nonneg (Complex.arg_nonneg_iff.2 h), Complex.arg_of_im_nonneg_of_ne_zero h hN']
  · rw [Complex.arg_of_im_neg (lt_of_not_ge h),abs_neg,abs_of_nonneg (Real.arccos_nonneg _)]

end GBLinnikMajorAnalyticLogRadius
#print axioms GBLinnikMajorAnalyticLogRadius.abs_z_arg

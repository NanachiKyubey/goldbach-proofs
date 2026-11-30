import GBLinnikWeilActualDecayCore
import GBLinnikWeilWeightedRow

open MeasureTheory Set
open scoped FourierTransform
namespace GBLinnikWeilActualDecay
open Real
noncomputable section

/-- The manuscript's actual width-V compact Weil–Cosine test. -/
def W (V u : ℝ) : ℂ := (Icc (-V) V).indicator (fun x => (W0 V |x|:ℂ)) u

private theorem W_eq (V : ℝ) :
    (fun u => (rexp (0*|u|):ℂ)*W V u) = W V := by simp

theorem amplified_eq (a V : ℝ) :
    (fun u => (rexp (a*|u|):ℂ)*W V u) =
      (Icc (-V) V).indicator (fun x => (g a V |x|:ℂ)) := by
  funext x
  unfold W g
  by_cases hx : x ∈ Icc (-V) V
  · rw [indicator_of_mem hx,indicator_of_mem hx,Complex.ofReal_mul]
  · rw [indicator_of_notMem hx,indicator_of_notMem hx,mul_zero]

theorem amplified_integrable (a V : ℝ) :
    Integrable (fun u => (rexp (a*|u|):ℂ)*W V u) := by
  rw [amplified_eq]
  exact (Complex.continuous_ofReal.comp ((g_continuous a V).comp continuous_abs))
    |>.integrableOn_Icc |>.integrable_indicator measurableSet_Icc

attribute [local irreducible] Real.cos Real.sin

theorem amplified_fourier (a V r : ℝ) (hv : 0 < V) :
    𝓕 (fun u => (rexp (a*|u|):ℂ)*W V u) (r/(2*π)) =
      ((2*∫ u in (0:ℝ)..V, g a V u*cos (r*u):ℝ):ℂ) := by
  let E : ℝ → ℂ := fun x => Complex.exp (((-r*x:ℝ):ℂ)*Complex.I)*(g a V |x|:ℂ)
  have h (x : ℝ) :
      Complex.exp (↑(-2*π*x*(r/(2*π))) * Complex.I) •
        (Icc (-V) V).indicator (fun u => (g a V |u|:ℂ)) x =
        (Icc (-V) V).indicator E x := by
    by_cases hx : x ∈ Icc (-V) V
    · rw [indicator_of_mem hx,indicator_of_mem hx,smul_eq_mul]
      have hp := pi_ne_zero
      rw [show -2*π*x*(r/(2*π)) = -r*x by field_simp]
    · rw [indicator_of_notMem hx,indicator_of_notMem hx,smul_zero]
  rw [amplified_eq,Real.fourier_real_eq_integral_exp_smul]
  simp_rw [h]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]
  have hE : Continuous E :=
    (Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_id))).mul continuous_const)).mul
      (Complex.continuous_ofReal.comp ((g_continuous a V).comp continuous_abs))
  have hEN : Continuous (fun x => E (-x)) := hE.comp continuous_neg
  have hneg : (∫ x in (-V)..(0:ℝ), E x) = ∫ x in (0:ℝ)..V, E (-x) := by
    simpa only [neg_zero] using (intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := V) E).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals (hE.intervalIntegrable _ 0)
    (hE.intervalIntegrable 0 _), hneg, ← intervalIntegral.integral_add
    (hEN.intervalIntegrable 0 _) (hE.intervalIntegrable 0 _)]
  have hp (x : ℝ) (hx : x ∈ Icc 0 V) :
      E (-x)+E x = ((2*(g a V x*cos (r*x)):ℝ):ℂ) := by
    dsimp [E]
    rw [abs_neg,abs_of_nonneg hx.1,show -r * -x = r*x by ring,
      show -r*x = -(r*x) by ring, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
      cos_neg, sin_neg]
    push_cast
    ring
  rw [intervalIntegral.integral_congr]
  · rw [intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
  · rw [uIcc_of_le hv.le]
    exact hp

theorem kernel_formula (a V τ t : ℝ) (hv : 0 < V) :
    GBLinnikWeilWeightedRow.kernel a τ (W V) t =
      ((2*∫ u in (0:ℝ)..V, g a V u*cos ((t-τ)*u):ℝ):ℂ) :=
  amplified_fourier a V (t-τ) hv

#print axioms kernel_formula
end
end GBLinnikWeilActualDecay

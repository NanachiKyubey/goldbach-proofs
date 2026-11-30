import GBLinnikMinorPoissonConvolution

open MeasureTheory
open scoped FourierTransform Convolution
namespace GBLinnikMinorPoisson
open Real

theorem poisson_semigroup (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (w : ℝ) :
    (poisson a ⋆[ContinuousLinearMap.mul ℂ ℂ] poisson b) w = poisson (a+b) w := by
  have hp : 𝓕 (decay b) = poisson b := funext (fun x => fourier_decay b x hb)
  have hm : (fun x => decay a x * decay b x) = decay (a+b) := by
    funext x
    unfold decay
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  rw [← hp, convolution_fourier a ha _ (decay_integrable b hb), hm,
    fourier_decay _ _ (add_pos ha hb)]

/-- Standard Fourier representation of an angular test by rescaling its time argument. -/
noncomputable def scaledTest (f : ℝ → ℂ) (x : ℝ) : ℂ := (2*π:ℝ) • f (2*π*x)

theorem scaledTest_integrable {f : ℝ → ℂ} (hf : Integrable f) : Integrable (scaledTest f) := by
  unfold scaledTest
  have h₀ : (2*π:ℝ) ≠ 0 := by positivity
  have h : Integrable (fun x => f (2*π*x)) := hf.comp_mul_left' h₀
  exact Integrable.smul (2*π:ℝ) h

theorem scaledTest_fourier (f : ℝ → ℂ) (t : ℝ) :
    𝓕 (scaledTest f) t = 𝓕 f (t/(2*π)) := by
  let g := fun u => phase (t/(2*π)) u * f u
  have h (x : ℝ) : phase t x * scaledTest f x = (2*π:ℝ) • g (2*π*x) := by
    unfold scaledTest g
    rw [Algebra.mul_smul_comm]
    congr 1
    unfold phase
    have hπ := pi_ne_zero
    rw [show -2*π*(t/(2*π))*(2*π*x) = -2*π*t*x by field_simp]
  rw [fourier_as_integral]
  simp_rw [h]
  rw [integral_smul, MeasureTheory.Measure.integral_comp_mul_left g (2*π),
    abs_of_pos (show 0 < ((2:ℝ)*π)⁻¹ by positivity), smul_smul]
  rw [mul_inv_cancel₀ (show (2:ℝ)*π ≠ 0 by positivity), one_smul, fourier_as_integral]

/-- Pointwise (P_a*J=H) at the angular frequency used by the zero row. -/
theorem angular_cancel_shift (a τ w : ℝ) (ha : 0 < a) (W : ℝ → ℂ)
    (hW : Integrable (fun u => (Real.exp (a*|u|):ℂ)*W u)) :
    (poisson a ⋆[ContinuousLinearMap.mul ℂ ℂ]
       (fun t => 𝓕 (fun u => (Real.exp (a*|u|):ℂ)*W u) ((t-τ)/(2*π)))) w =
      𝓕 W ((w-τ)/(2*π)) := by
  have he : (fun x => (decay a x)⁻¹*scaledTest W x) =
      scaledTest (fun u => (Real.exp (a*|u|):ℂ)*W u) := by
    funext x
    unfold decay scaledTest
    rw [Algebra.mul_smul_comm, ← Complex.ofReal_inv, ← Real.exp_neg]
    dsimp
    rw [abs_mul, abs_of_pos (show 0 < (2:ℝ)*π by positivity)]
    rw [show -(-2*π*a*|x|)=a*(2*π*|x|) by ring]
  simpa only [he,scaledTest_fourier] using
    cancel_shift a τ w ha (scaledTest W) (he.symm ▸ scaledTest_integrable hW)

#print axioms poisson_semigroup
#print axioms angular_cancel_shift
end GBLinnikMinorPoisson

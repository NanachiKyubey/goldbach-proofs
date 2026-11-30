import GBLinnikMinorPoisson

open MeasureTheory Set
open scoped FourierTransform Convolution
namespace GBLinnikMinorPoisson
open Real

noncomputable def phase (w u : ℝ) : ℂ := Complex.exp (((-2*π*w*u:ℝ):ℂ)*Complex.I)

theorem norm_phase (w u : ℝ) : ‖phase w u‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_swap (w u : ℝ) : phase w u = phase u w := by
  unfold phase
  rw [show -2*π*w*u = -2*π*u*w by ring]

theorem phase_neg (w u : ℝ) : phase (-w) u = phase w (-u) := by
  unfold phase
  rw [show -2*π*(-w)*u = -2*π*w*(-u) by ring]

theorem phase_sub (w x u : ℝ) : phase (w-x) u = phase w u * phase (-u) x := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem phase_continuous (w : ℝ) : Continuous (phase w) := by
  unfold phase
  fun_prop

theorem fourier_as_integral (f : ℝ → ℂ) (w : ℝ) :
    𝓕 f w = ∫ x, phase w x * f x := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  change Complex.exp (↑(-2*π*x*w)*Complex.I)*f x =
    Complex.exp (↑(-2*π*w*x)*Complex.I)*f x
  rw [show -2*π*x*w = -2*π*w*x by ring]

theorem decay_even (a u : ℝ) : decay a (-u) = decay a u := by simp [decay]

/-- Direct Fubini identity for the Poisson convolution with the Fourier transform
of an integrable compact-side test. No integrability prerequisite on the Fourier
transform itself is required for this identity. -/
theorem convolution_fourier (a : ℝ) (ha : 0 < a) (f : ℝ → ℂ) (hf : Integrable f)
    (w : ℝ) :
    (poisson a ⋆[ContinuousLinearMap.mul ℂ ℂ] (𝓕 f)) w =
      𝓕 (fun u => decay a u * f u) w := by
  let K (x u : ℝ) := poisson a x * (phase (w-x) u * f u)
  have hp := poisson_integrable a ha
  have hprod := hp.norm.mul_prod hf.norm
  have hC : Continuous (fun xu : ℝ × ℝ => phase (w-xu.1) xu.2) := by
    unfold phase
    fun_prop
  have hm : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume) :=
    hp.aestronglyMeasurable.comp_fst.mul (hC.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd)
  have hi : Integrable (Function.uncurry K) (volume.prod volume) := by
    refine hprod.mono hm ?_
    apply Filter.Eventually.of_forall
    intro xu
    simp [Function.uncurry,K,norm_mul,norm_phase]
  calc
    _ = ∫ x, ∫ u, K x u := by
      unfold MeasureTheory.convolution
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      change poisson a x * 𝓕 f (w-x) = _
      rw [fourier_as_integral, ← integral_const_mul]
    _ = ∫ u, ∫ x, K x u := integral_integral_swap hi
    _ = 𝓕 (fun u => decay a u*f u) w := by
      rw [fourier_as_integral]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro u
      calc
        _ = (∫ x, phase (-u) x * poisson a x) * (phase w u*f u) := by
          rw [← integral_mul_const]
          apply integral_congr_ae
          apply Filter.Eventually.of_forall
          intro x
          dsimp [K]
          rw [phase_sub]
          ring
        _ = _ := by
          rw [← fourier_as_integral, fourier_poisson a (-u) ha, decay_even]
          ring

theorem angular_fourier_poisson (a u : ℝ) (ha : 0 < a) :
    𝓕 (poisson a) (u/(2*π)) = (Real.exp (-a*|u|) : ℂ) := by
  rw [fourier_poisson a _ ha, decay, abs_div, abs_of_pos (show 0 < 2*π by positivity)]
  have hp := pi_ne_zero
  rw [show -2*π*a*(|u|/(2*π)) = -a*|u| by field_simp]

/-- The model exact cancellation, including the shift `τ` in the frequency
variable. Write `τ/(2π)` for an angular shift `τ`. -/
theorem cancel_shift (a τ w : ℝ) (ha : 0 < a) (f : ℝ → ℂ)
    (hf : Integrable (fun u => (decay a u)⁻¹*f u)) :
    (poisson a ⋆[ContinuousLinearMap.mul ℂ ℂ]
       (fun t => 𝓕 (fun u => (decay a u)⁻¹*f u) (t-τ))) w = 𝓕 f (w-τ) := by
  have h := convolution_fourier a ha (fun u => (decay a u)⁻¹*f u) hf (w-τ)
  have hcancel : (fun u => decay a u*((decay a u)⁻¹*f u)) = f := by
    funext u
    have hn : decay a u ≠ 0 := by unfold decay; exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
    rw [← mul_assoc,mul_inv_cancel₀ hn,one_mul]
  rw [hcancel] at h
  rw [← h]
  unfold MeasureTheory.convolution
  simp only [ContinuousLinearMap.mul_apply']
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by dsimp; rw [show w-x-τ=w-τ-x by ring])

#print axioms angular_fourier_poisson
#print axioms cancel_shift
end GBLinnikMinorPoisson

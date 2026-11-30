import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Fourier.Inversion

open MeasureTheory Set
open scoped FourierTransform
namespace GBLinnikMinorPoisson
open Real

noncomputable def poisson (a t : ℝ) : ℂ := ((a/(π*(a^2+t^2)):ℝ):ℂ)

noncomputable def decay (a x : ℝ) : ℂ := (Real.exp (-2*π*a*|x|) : ℂ)

theorem poisson_integrable (a : ℝ) (ha : 0 < a) : Integrable (poisson a) := by
  have hI : Integrable (fun t : ℝ => (1+(a⁻¹*t)^2)⁻¹) :=
    integrable_inv_one_add_sq.comp_mul_left' (show a⁻¹ ≠ 0 by positivity)
  have h : (fun t : ℝ => a/(π*(a^2+t^2))) =
      fun t : ℝ => (π*a)⁻¹ * (1+(a⁻¹*t)^2)⁻¹ := by
    funext t
    have h₀ := ha.ne'
    have hπ := pi_ne_zero
    have hd : 0 < a^2+t^2 := by positivity
    have hd' : 0 < 1+(a⁻¹*t)^2 := by positivity
    field_simp
  exact ((hI.const_mul ((π*a)⁻¹)).ofReal).congr (Filter.Eventually.of_forall
    fun x => congrArg Complex.ofReal (congrFun h x).symm)

theorem decay_continuous (a : ℝ) : Continuous (decay a) := by
  unfold decay
  fun_prop

private theorem decay_eq (a x : ℝ) :
    decay a x = Complex.exp (((-2*π*a*|x|:ℝ):ℂ)) := by unfold decay; rw [Complex.ofReal_exp]

theorem decay_integrable (a : ℝ) (ha : 0 < a) : Integrable (decay a) := by
  have hpa : 0 < 2*π*a := by positivity
  have hpos : IntegrableOn (decay a) (Ioi 0) := by
    refine (integrableOn_exp_mul_complex_Ioi (a := ((-2*π*a:ℝ):ℂ)) (by simp; linarith) 0).congr_fun ?_ measurableSet_Ioi
    intro x hx
    simp only [decay_eq, abs_of_pos (mem_Ioi.mp hx), Complex.ofReal_mul]
  have hneg : IntegrableOn (decay a) (Iic 0) := by
    refine (integrableOn_exp_mul_complex_Iic (a := ((2*π*a:ℝ):ℂ)) (by simpa) 0).congr_fun ?_ measurableSet_Iic
    intro x hx
    simp only [decay_eq, abs_of_nonpos (mem_Iic.mp hx), Complex.ofReal_mul, Complex.ofReal_neg]
    congr 1
    ring
  have hI := hneg.union hpos
  rwa [Iic_union_Ioi, integrableOn_univ] at hI

theorem fourier_decay (a w : ℝ) (ha : 0 < a) :
    𝓕 (decay a) w = poisson a w := by
  let M : ℂ := ((-2*π*a:ℝ):ℂ) - ((2*π*w:ℝ):ℂ)*Complex.I
  let P : ℂ := ((2*π*a:ℝ):ℂ) - ((2*π*w:ℝ):ℂ)*Complex.I
  let g := fun x : ℝ => Complex.exp (↑(-2*π*x*w)*Complex.I) • decay a x
  have hpa : 0 < 2*π*a := by positivity
  have hM : M.re < 0 := by simp [M,Complex.mul_re]; linarith
  have hP : 0 < P.re := by simpa [P,Complex.mul_re]
  have h₁ (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) : g x = Complex.exp (M*x) := by
    dsimp [g]
    rw [decay_eq,abs_of_pos (mem_Ioi.mp hx), ← Complex.exp_add]
    unfold M
    push_cast
    congr 1
    ring
  have h₂ (x : ℝ) (hx : x ∈ Iic (0:ℝ)) : g x = Complex.exp (P*x) := by
    dsimp [g]
    rw [decay_eq,abs_of_nonpos (mem_Iic.mp hx), ← Complex.exp_add]
    unfold P
    push_cast
    congr 1
    ring
  have hi₁ := (integrableOn_exp_mul_complex_Ioi hM 0).congr_fun (fun x hx => (h₁ x hx).symm) measurableSet_Ioi
  have hi₂ := (integrableOn_exp_mul_complex_Iic hP 0).congr_fun (fun x hx => (h₂ x hx).symm) measurableSet_Iic
  rw [Real.fourier_real_eq_integral_exp_smul]
  change (∫ x, g x) = _
  rw [← Measure.restrict_univ (μ := volume), ← Iic_union_Ioi (a := (0:ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hi₂ hi₁,
    setIntegral_congr_fun measurableSet_Iic h₂, setIntegral_congr_fun measurableSet_Ioi h₁,
    integral_exp_mul_complex_Iic hP, integral_exp_mul_complex_Ioi hM]
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero]
  have hMne : M ≠ 0 := by intro e; simp [e] at hM
  have hPne : P ≠ 0 := by intro e; simp [e] at hP
  have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have ha' : (0:ℝ)<a^2+w^2 := by positivity
  have hD : (a:ℂ)^2+(w:ℂ)^2 ≠ 0 := by exact_mod_cast ha'.ne'
  unfold poisson
  push_cast
  field_simp
  unfold M P
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Fourier multiplier of the normalized Poisson kernel, with Mathlib's
Fourier convention. Evaluation at (u/(2π)) gives the angular convention. -/
theorem fourier_poisson (a w : ℝ) (ha : 0 < a) :
    𝓕 (poisson a) w = decay a w := by
  have he : 𝓕 (decay a) = poisson a := funext fun w => fourier_decay a w ha
  have hi : Integrable (𝓕 (decay a)) := he.symm ▸ poisson_integrable a ha
  have h := (decay_integrable a ha).fourierInv_fourier_eq hi
    ((decay_continuous a).continuousAt (x := -w))
  rw [he,Real.fourierInv_eq_fourier_neg,neg_neg] at h
  simpa only [decay,abs_neg] using h

#print axioms fourier_decay
#print axioms fourier_poisson
end GBLinnikMinorPoisson

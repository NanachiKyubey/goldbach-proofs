import GBLinnikMajorAnalyticGammaLaplace

open Complex Set MeasureTheory Filter
open scoped Topology
namespace GBLinnikMajorAnalyticContourVertical
open GBLinnikMajorAnalyticGammaLaplace

noncomputable section

lemma exp_abs_integrable {d : ℝ} (hd : 0<d) :
    Integrable (fun t : ℝ => Real.exp (-d*|t|)) := by
  have h := GBLinnikMajorAnalyticPoissonMoments.scale_integrable 0
    (T := 2/d) (by positivity : 0<2/d)
  have he (t : ℝ) : -2*|t/(2/d)| = -d*|t| := by
    rw [abs_div,abs_of_pos (show 0<2/d by positivity)]
    field_simp
  simpa only [GBLinnikMajorAnalyticPoissonMoments.f,pow_zero,one_mul,he] using h

lemma poly_exp_abs_integrable (n : ℕ) {d : ℝ} (hd : 0<d) :
    Integrable (fun t : ℝ => (1+|t|)^n*Real.exp (-d*|t|)) := by
  let A : ℝ := (n.factorial:ℝ)/(d/2)^n
  let B : ℝ := A * Real.exp (d/2)
  have hd2 : 0<d/2 := by positivity
  have hB := (exp_abs_integrable hd2).const_mul B
  have hContinuity : Continuous (fun t : ℝ => (1+|t|)^n*Real.exp (-d*|t|)) := by fun_prop
  apply hB.mono' hContinuity.aestronglyMeasurable
  apply Eventually.of_forall
  intro t
  have h₀ : 0 ≤ (d/2)*(1+|t|) := by positivity
  have h := Real.pow_div_factorial_le_exp _ h₀ n
  rw [mul_pow,div_le_iff₀ (by positivity)] at h
  have hp : (1+|t|)^n ≤ A * Real.exp ((d/2)*(1+|t|)) := by
    unfold A
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    convert h using 1 <;> ring
  have hh := mul_le_mul_of_nonneg_right hp (Real.exp_pos (-d*|t|)).le
  rw [Real.norm_of_nonneg (by positivity)]
  apply hh.trans_eq
  unfold B
  rw [mul_assoc,← Real.exp_add,mul_assoc,← Real.exp_add]
  congr 2
  ring

/-- Vertical contour products with polynomially bounded log derivatives are
integrable for every fixed Laplace parameter in the open right half-plane. -/
theorem vertical_integrable_of_poly {G : ℂ → ℂ} {z : ℂ} (hz : 0<z.re)
    {a : ℝ} (ha : 0<a) {C : ℝ} (hC : 0≤C) (n : ℕ)
    (hcont : Continuous (fun t : ℝ => G (a+(t:ℂ)*I)))
    (hg : ∀ t : ℝ, ‖G (a+(t:ℂ)*I)‖ ≤ C*(1+|t|)^n) :
    Integrable (fun t : ℝ => G (a+(t:ℂ)*I)*K z (a+(t:ℂ)*I)) := by
  obtain ⟨A,d,hA,hd,hK⟩ := K_exp_strip hz ha (le_refl a)
  have hBound := (poly_exp_abs_integrable n hd).const_mul (C*A)
  have hV := K_vertical_integrable hz ha
  apply hBound.mono' (hcont.aestronglyMeasurable.mul hV.aestronglyMeasurable)
  apply Eventually.of_forall
  intro t
  simp only [Pi.mul_apply,norm_mul]
  have h := hK (a+(t:ℂ)*I) (by simp [add_re,mul_re]) (by simp [add_re,mul_re])
  simp only [add_im,mul_im,ofReal_im,ofReal_re,I_re,I_im,mul_one,mul_zero,add_zero,zero_add] at h
  apply (mul_le_mul (hg t) h (norm_nonneg _) (by positivity)).trans_eq
  ring

end
end GBLinnikMajorAnalyticContourVertical
#print axioms GBLinnikMajorAnalyticContourVertical.vertical_integrable_of_poly

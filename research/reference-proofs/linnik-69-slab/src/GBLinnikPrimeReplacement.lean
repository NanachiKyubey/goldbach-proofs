import GBLinnikPaperInterface

open MeasureTheory
namespace GBLinnikPrimeReplacement

theorem pointwise_replacement (S M h : ℂ) {t : ℝ} (ht : 0 < t) (hh : ‖h‖ ≤ 1) :
    ‖(S^2-M^2)*h‖ ≤ (1+t)*‖S-M‖^2 + ‖M‖^2/t := by
  have hfac : S^2-M^2 = (S-M)^2+2*M*(S-M) := by ring
  have hraw : ‖S^2-M^2‖ ≤ ‖S-M‖^2 + 2*‖M‖*‖S-M‖ := by
    rw [hfac]
    have h := norm_add_le ((S-M)^2) (2*M*(S-M))
    simpa [norm_mul,norm_pow] using h
  have hprod := mul_le_mul_of_nonneg_left hh (norm_nonneg (S^2-M^2))
  have hYoung : 2*‖M‖*‖S-M‖ ≤ t*‖S-M‖^2 + ‖M‖^2/t := by
    have H := sq_nonneg (t*‖S-M‖ - ‖M‖)
    have h1 : t*(‖M‖^2/t) = ‖M‖^2 := by field_simp
    apply (le_of_mul_le_mul_left _ ht)
    nlinarith only [H,h1]
  rw [norm_mul]
  nlinarith only [hprod,hraw,hYoung]

theorem integral_replacement {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (S M h : α → ℂ) {t : ℝ} (ht : 0 < t) (hh : ∀ᵐ x ∂μ, ‖h x‖ ≤ 1)
    (hErr : Integrable (fun x => (S x^2-M x^2)*h x) μ)
    (hD : Integrable (fun x => ‖S x-M x‖^2) μ)
    (hM : Integrable (fun x => ‖M x‖^2) μ) :
    ‖∫ x, (S x^2-M x^2)*h x ∂μ‖ ≤
      (1+t)*(∫ x, ‖S x-M x‖^2 ∂μ) + (∫ x, ‖M x‖^2 ∂μ)/t := by
  have hB : Integrable (fun x => (1+t)*‖S x-M x‖^2 + ‖M x‖^2/t) μ :=
    (hD.const_mul (1+t)).add (hM.div_const t)
  have hb := integral_mono_ae hErr.norm hB (hh.mono (fun x hx => pointwise_replacement (S x) (M x) (h x) ht hx))
  calc
    _ ≤ ∫ x, ‖(S x^2-M x^2)*h x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ _ := hb
    _ = _ := by rw [integral_add (hD.const_mul (1+t)) (hM.div_const t), integral_const_mul, integral_div]

end GBLinnikPrimeReplacement
#print axioms GBLinnikPrimeReplacement.integral_replacement

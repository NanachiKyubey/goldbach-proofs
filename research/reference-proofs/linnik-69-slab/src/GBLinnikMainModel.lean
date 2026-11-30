import GBLinnikMinor
import GBLinnikPrimeReplacement

open MeasureTheory Finset
namespace GBLinnikMainModel
open GBLinnikBudget GBLinnikCircle GBLinnikFourier GBLinnikMinor GBLinnikSlabs

theorem phase_norm_le_one (N d : ℕ) (hn : baseN < N) (hD : d ≤ 10) (t : ℝ) :
    ‖shiftedPolynomial d (shiftSpectrum (slab N) t) * wave (-(N:ℤ)) t‖ ≤ 1 := by
  rw [norm_mul,norm_wave,mul_one]
  have hL : 4 ≤ slab N := (by decide : 4 ≤ 71).trans (minSlab hn)
  have hG := norm_shift (slab N) hL t
  exact (poly_bound hD hG (shift_disk (slab N) hL t)).trans (by
    simpa using pow_le_pow_left₀ (norm_nonneg (shiftSpectrum (slab N) t)) hG 2)

theorem side_lower_from_model (N d : ℕ) (hn : baseN < N) (hD : d ≤ 10)
    (arc : Set ℝ) (M : ℝ → ℂ) (hM : Continuous M)
    {t : ℝ} (ht : 0 < t) :
    let μ := unitMeasure.restrict arc
    let S := primeSpectrum N ArithmeticFunction.vonMangoldt
    let h : ℝ → ℂ := fun β => shiftedPolynomial d (shiftSpectrum (slab N) β) * wave (-(N:ℤ)) β
    (∫ β, M β ^ 2*h β ∂μ).re -
      ((1+t)*(∫ β, ‖S β - M β‖^2 ∂μ) + (∫ β, ‖M β‖^2 ∂μ)/t) ≤ side N d arc := by
  dsimp only
  let μ := unitMeasure.restrict arc
  let S := primeSpectrum N ArithmeticFunction.vonMangoldt
  let h : ℝ → ℂ := fun β => shiftedPolynomial d (shiftSpectrum (slab N) β) * wave (-(N:ℤ)) β
  have hS : Continuous S := primeSpectrum_cont N ArithmeticFunction.vonMangoldt
  have hShift := shiftSpectrum_cont (slab N)
  have hh : Continuous h := by unfold h shiftedPolynomial wave; fun_prop
  have prov (f : ℝ → ℂ) (hc : Continuous f) : Integrable f μ :=
     ((hc.intervalIntegrable 0 1).1).integrableOn
  have provR (f : ℝ → ℝ) (hc : Continuous f) : Integrable f μ :=
     ((hc.intervalIntegrable 0 1).1).integrableOn
  have hErr : Integrable (fun β => (S β ^ 2 - M β ^ 2)*h β) μ := prov _ (by fun_prop)
  have hD' : Integrable (fun β => ‖S β-M β‖ ^ 2) μ := provR _ (by fun_prop)
  have hM' : Integrable (fun β => ‖M β‖ ^ 2) μ := provR _ (by fun_prop)
  have hb := GBLinnikPrimeReplacement.integral_replacement μ S M h ht
    (ae_of_all _ (fun β => phase_norm_le_one N d hn hD β)) hErr hD' hM'
  have hI : (∫ β, (S β ^ 2 - M β ^ 2)*h β ∂μ) =
      (∫ β, S β ^ 2*h β ∂μ) - (∫ β, M β ^ 2*h β ∂μ) := by
    simp_rw [sub_mul]
    rw [integral_sub (prov _ (by fun_prop)) (prov _ (by fun_prop))]
  rw [hI] at hb
  have hr := (abs_le.mp ((Complex.abs_re_le_norm _).trans hb)).1
  rw [Complex.sub_re] at hr
  have hs : (∫ β, S β ^ 2*h β ∂μ).re = side N d arc := by
    unfold side
    have he (β : ℝ) : S β ^ 2*h β = integrand N d β := by
      unfold S h integrand
      ring
    simp_rw [he]
    rfl
  change (∫ β, M β ^ 2*h β ∂μ).re -
      ((1+t)*(∫ β, ‖S β-M β‖^2 ∂μ) + (∫ β, ‖M β‖^2 ∂μ)/t) ≤ side N d arc
  linarith only [hr,hs]

end GBLinnikMainModel
#print axioms GBLinnikMainModel.side_lower_from_model

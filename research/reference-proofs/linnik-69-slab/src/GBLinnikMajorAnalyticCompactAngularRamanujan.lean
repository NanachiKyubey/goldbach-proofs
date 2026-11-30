import GBLinnikMajorAnalyticCompactNonPrincipal

open MeasureTheory Finset
open scoped ComplexConjugate
namespace GBLinnikMajorAnalyticCompactGeometryPull
open GBLinnikCircle GBLinnikFourier GBLinnikMajor GBLinnikWeights
open GBLinnikMajorAnalyticCompactGauss (wave_add_arg)
open GBLinnikMajorAnalyticCompactPrimePower (wave_conj)

noncomputable section

def shFreq {K : ℕ} (j : Fin K) : ℤ := ((2^(j.val+1):ℕ):ℤ)
def ram (q : ℕ) (r : ℤ) : ℂ :=
  ∑ a ∈ reduced q, wave r ((a.val:ℝ)/q)

def rhoTransform (N : ℕ) (r : ℤ) : ℂ :=
  (∫ β in -(1/2:ℝ)..1/2,(rho N β:ℂ)*wave r β)/((3:ℝ)*N/8:ℝ)

lemma square_expansion (K : ℕ) (t : ℝ) :
    ((‖shiftSpectrum K t‖^2:ℝ):ℂ) =
      ∑ m : Fin K, ∑ n : Fin K,
        ((weight K m*weight K n:ℝ):ℂ)*wave (shFreq m-shFreq n) t := by
  have he : ((‖shiftSpectrum K t‖^2:ℝ):ℂ) =
      shiftSpectrum K t * (starRingEnd ℂ) (shiftSpectrum K t) := by
    rw [Complex.mul_conj']
    norm_cast
  rw [he]
  unfold shiftSpectrum GBLinnikCircle.spectrum
  simp only [map_sum,map_mul,Complex.conj_ofReal,wave_conj,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro n _
  rw [sub_eq_add_neg,wave_add,Complex.ofReal_mul]
  unfold shFreq
  ring

theorem angular_square_ram (K q : ℕ) (β : ℝ) :
    (∑ a ∈ reduced q, ((‖shiftSpectrum K ((a.val:ℝ)/q+β)‖^2:ℝ):ℂ)) =
      ∑ m : Fin K, ∑ n : Fin K,
        ((((weight K m*weight K n:ℝ):ℂ))*ram q (shFreq m-shFreq n))*
          wave (shFreq m-shFreq n) β := by
  simp_rw [square_expansion,wave_add_arg]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  unfold ram
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Exact Fourier/Ramanujan form for a full denominator's remaining-model
quadratic majorant, at the actual discrete-taper normalization. -/
theorem angular_square_integrated (N K q : ℕ) :
    (∫ β in -(1/2:ℝ)..1/2,(rho N β:ℂ)*
      (∑ a ∈ reduced q, ((‖shiftSpectrum K ((a.val:ℝ)/q+β)‖^2:ℝ):ℂ)))/((3:ℝ)*N/8:ℝ) =
      ∑ m : Fin K, ∑ n : Fin K, ((weight K m*weight K n:ℝ):ℂ)*
        ram q (shFreq m-shFreq n)*rhoTransform N (shFreq m-shFreq n) := by
  simp_rw [angular_square_ram,Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum,Finset.sum_div]
  · apply Finset.sum_congr rfl
    intro m _
    rw [intervalIntegral.integral_finsetSum,Finset.sum_div]
    · apply Finset.sum_congr rfl
      intro n _
      have he (β : ℝ) :
          (rho N β:ℂ)*((((weight K m*weight K n:ℝ):ℂ))*ram q (shFreq m-shFreq n)*
            wave (shFreq m-shFreq n) β) =
          ((((weight K m*weight K n:ℝ):ℂ))*ram q (shFreq m-shFreq n))*((rho N β:ℂ)*wave (shFreq m-shFreq n) β) := by ring
      simp_rw [he,intervalIntegral.integral_const_mul]
      unfold rhoTransform
      ring
    · intro n _
      apply Continuous.intervalIntegrable
      have h1 : Continuous (fun β => (rho N β:ℂ)) := Complex.continuous_ofReal.comp (rho_continuous N)
      unfold wave
      fun_prop
  · intro m _
    apply Continuous.intervalIntegrable
    apply continuous_finsetSum
    intro n _
    have h1 : Continuous (fun β => (rho N β:ℂ)) := Complex.continuous_ofReal.comp (rho_continuous N)
    unfold wave
    fun_prop

end
end GBLinnikMajorAnalyticCompactGeometryPull
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.angular_square_integrated

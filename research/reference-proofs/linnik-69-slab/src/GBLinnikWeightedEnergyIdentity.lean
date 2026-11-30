import GBLinnikMajorParseval
import GBLinnikMajorAnalyticCompactOddFrozen
import GBLinnikOddCirclePeriod

open Finset Real
noncomputable section
namespace GBLinnikWeightedEnergyIdentity
open GBLinnikCircle GBLinnikFourier GBLinnikMajor
open GBLinnikSlabs GBLinnikWeights
open GBLinnikMajorAnalyticCompactOddFrozen
open GBLinnikMajorAnalyticCompactPrimePower

theorem finite_pairs {ι : Type*} (s : Finset ι) (a : ι→ℝ) (f : ι→ℤ) :
    (∫ t in (0:ℝ)..1, ‖GBLinnikCircle.spectrum s (fun i => (a i:ℂ)) f t‖^2) =
      ∑ ij ∈ (s ×ˢ s).filter (fun ij => f ij.1=f ij.2), a ij.1*a ij.2 := by
  have hfun (t : ℝ) :
      ((‖GBLinnikCircle.spectrum s (fun i => (a i : ℂ)) f t‖^2 : ℝ):ℂ) =
      ∑ ij ∈ s ×ˢ s, (a ij.1 : ℂ) * (a ij.2 : ℂ) * wave (f ij.1 - f ij.2) t := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    have hconj : (starRingEnd ℂ) (GBLinnikCircle.spectrum s (fun i => (a i:ℂ)) f t) =
      GBLinnikCircle.spectrum s (fun i => (a i:ℂ)) (fun i => -f i) t := by
      simp [GBLinnikCircle.spectrum,map_sum,map_mul,conj_wave]
    rw [hconj,spectrum_mul]
    rfl
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [hfun]
  have h := finite_fourier_coeff (s ×ˢ s) (fun ij => (a ij.1 : ℂ) * (a ij.2 : ℂ))
    (fun ij => f ij.1-f ij.2) 0
  simp only [sub_zero,sub_eq_zero] at h
  rw [h]
  push_cast
  rfl

def pairSet (N L : ℕ) := (Finset.Ico 1 (N+1)) ×ˢ (univ : Finset (Fin L))

def pairCoef (N L : ℕ) (i : ℕ × Fin L) : ℝ :=
  (oddPrimeLog i.1*Real.sin (π*(i.1:ℝ)/N)^2) * GBLinnikWeights.weight L i.2

def pairFreq {L : ℕ} (i : ℕ × Fin L) : ℤ :=
  (i.1:ℤ) + (2^(i.2.val+1):ℕ)

theorem weighted_energy (N L : ℕ) :
    (∫ t in (0:ℝ)..1, ‖oddPrime N t‖^2*‖shiftSpectrum L t‖^2) =
       ∑ ij ∈ ((pairSet N L) ×ˢ (pairSet N L)).filter
         (fun ij => pairFreq ij.1=pairFreq ij.2), pairCoef N L ij.1*pairCoef N L ij.2 := by
  have h (t : ℝ) : oddPrime N t*shiftSpectrum L t =
      GBLinnikCircle.spectrum (pairSet N L) (fun i => (pairCoef N L i:ℂ)) pairFreq t := by
    rw [oddPrime_spectrum]
    unfold primeSpectrum shiftSpectrum
    rw [spectrum_mul]
    unfold pairSet pairCoef pairFreq sineCoeff
    push_cast
    rfl
  calc
    _ = ∫ t in (0:ℝ)..1, ‖oddPrime N t*shiftSpectrum L t‖^2 := by
      simp only [norm_mul,mul_pow]
    _ = _ := by
      simp_rw [h]
      exact finite_pairs _ _ _

#print axioms weighted_energy
end GBLinnikWeightedEnergyIdentity

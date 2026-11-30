import GBLinnikOuterActual

open MeasureTheory Set Finset
noncomputable section
namespace GBLinnikMinorDyadicMerge
open GBLinnikOuterActual GBLinnikOddCirclePeriod GBLinnikSlabs GBLinnikCircle
open GBLinnikMajorAnalyticCompactPrimePower GBLinnikMajorAnalyticCompactOddFrozen

theorem integrable_energy (N : ℕ) (L : ℝ) :
    IntegrableOn (fun t => G N t*‖oddPrime N t‖^2) (Ioc (-L) (1-L)) := by
  have hP : Continuous (oddPrime N) := by
    rw [show oddPrime N = primeSpectrum N oddPrimeLog by exact funext (oddPrime_spectrum N)]
    exact primeSpectrum_cont _ _
  have hG : Continuous (G N) := (shiftSpectrum_cont (slab N)).norm.pow 2
  exact ((hG.mul (hP.norm.pow 2)).integrableOn_Icc (μ:=volume) (a:=-L) (b:=1-L)).mono_set
    Ioc_subset_Icc_self

/-- Glue the minor-above-clipping estimate and the dyadic-only estimate. The
clipping energy for the dyadic part is nonnegative and need not be charged
twice. All sets are subsets of the same shifted period. -/
theorem minor_with_dyadic {N d : ℕ} {L H exc dyad : ℝ} {B D : Set ℝ}
    (hH : 0≤H) (hD : MeasurableSet D) (hDP : D⊆Ioc (-L) (1-L) \ B)
    (hMinor :
      -H*E N ((Ioc (-L) (1-L) \ B) \ D)-exc ≤ J N d ((Ioc (-L) (1-L) \ B) \ D))
    (hDyad : -dyad ≤ J N d D) :
    -H*E N (Ioc (-L) (1-L) \ B)-(exc+dyad) ≤ J N d (Ioc (-L) (1-L) \ B) := by
  let S := Ioc (-L) (1-L) \ B
  have hf : IntegrableOn (f N d) (Ioc (-L) (1-L)) :=
    ((f_continuous N d).integrableOn_Icc (μ:=volume) (a:=-L) (b:=1-L)).mono_set Ioc_subset_Icc_self
  have hJ : J N d D + J N d (S \ D) = J N d S :=
    split_set hD hDP _ (hf.mono_set sdiff_subset).re
  have hE : E N D + E N (S \ D) = E N S :=
    split_set hD hDP _ ((integrable_energy N L).mono_set sdiff_subset)
  have hEN : 0 ≤ E N D := by
    exact integral_nonneg (fun t => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hEH : -H*E N (S \ D) ≥ -H*E N S := by
    have hh := mul_nonneg hH hEN
    have hM := congrArg (H*·) hE
    rw [mul_add] at hM
    linarith only [hh,hM]
  linarith only [hJ,hMinor,hDyad,hEH]

#print axioms minor_with_dyadic
end GBLinnikMinorDyadicMerge

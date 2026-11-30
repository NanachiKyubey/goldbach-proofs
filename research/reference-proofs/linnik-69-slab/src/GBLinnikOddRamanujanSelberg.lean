import GBLinnikOddRamanujanFactor
import GBLinnikSelbergAssembly

open Finset
namespace GBLinnikSelbergWeighted
open GBLinnikMajorAnalyticCompactGeometryPull

/-- The finite shift factor used by Selberg is bounded by the full factor
appearing in the exact infinite Ramanujan series. -/
theorem shiftEuler_le_full {z h : ℕ} (hh : 0<h) :
    shiftEuler z h ≤ fullShiftEuler h := by
  let P := cutoffProduct z
  let d := P.gcd h
  have hpSet : P.primeFactors = cutoffPrimes z := by
    exact Nat.primeFactors_prod (fun _ hp => (mem_filter.mp hp).2.1)
  have hsub : d.primeFactors ⊆ h.primeFactors.filter Odd := by
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hP : p ∣ P := hd.trans (Nat.gcd_dvd_left _ _)
    have hPh : p ∣ h := hd.trans (Nat.gcd_dvd_right _ _)
    have hP0 : P ≠ 0 := by
      unfold P cutoffProduct
      exact Finset.prod_ne_zero_iff.mpr (fun _ hr => ((mem_filter.mp hr).2.1).ne_zero)
    have hps := hp'.mem_primeFactors hP hP0
    rw [hpSet] at hps
    exact mem_filter.mpr ⟨hp'.mem_primeFactors hPh hh.ne', (mem_filter.mp hps).2.2⟩
  unfold shiftEuler fullShiftEuler
  apply Finset.prod_le_prod_of_subset_of_one_le₀ hsub
  · intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    have h2 : (2:ℝ)≤p := by exact_mod_cast pp.two_le
    exact zero_le_one.trans (by linarith [one_div_nonneg.mpr (show (0:ℝ)≤p-2 by linarith)])
  · intro p hp _
    have pp := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
    have h2 : (2:ℝ)≤p := by exact_mod_cast pp.two_le
    linarith [one_div_nonneg.mpr (show (0:ℝ)≤p-2 by linarith)]

/-- The exact true off-diagonal Ramanujan mass dominates the Selberg
normalizing factor, without assuming any series identity. -/
theorem shiftEuler_le_oddRamSeries {z h : ℕ} (hh : 0<h) :
    twinPrimeConstant * shiftEuler z h ≤ oddRamSeries h := by
  rw [oddRamSeries_shift_factor hh]
  exact mul_le_mul_of_nonneg_left (shiftEuler_le_full hh) twinPrimeConstant_nonneg

end GBLinnikSelbergWeighted

#print axioms GBLinnikSelbergWeighted.shiftEuler_le_oddRamSeries

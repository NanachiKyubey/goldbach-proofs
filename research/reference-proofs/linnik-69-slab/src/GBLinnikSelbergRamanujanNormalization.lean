import GBLinnikOddRamanujanSelberg
import GBLinnikTwinPrimeBound

open Finset
namespace GBLinnikSelbergWeighted
open GBLinnikMajorAnalyticCompactGeometryPull

/-- The exact directed factor used in the Selberg cells is no larger than
the true full coefficient of the off-diagonal Ramanujan sum. -/
theorem directed_shiftEuler_le_oddRamMass {z h : ℕ} (hh : 0<h) :
    (1.31973980:ℝ) * shiftEuler z h ≤ 2 * oddRamSeries h := by
  have hnon : 0 ≤ shiftEuler z h := by
    unfold shiftEuler
    apply prod_nonneg
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpR : (2:ℝ) ≤ p := by exact_mod_cast hprime.two_le
    have hq := one_div_nonneg.mpr (show (0:ℝ) ≤ (p:ℝ)-2 by linarith)
    linarith
  calc
    _ ≤ (2*twinPrimeConstant) * shiftEuler z h :=
      mul_le_mul_of_nonneg_right two_twinPrimeConstant_lower hnon
    _ = 2*(twinPrimeConstant*shiftEuler z h) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (shiftEuler_le_oddRamSeries hh) (by norm_num)

end GBLinnikSelbergWeighted

#print axioms GBLinnikSelbergWeighted.directed_shiftEuler_le_oddRamMass

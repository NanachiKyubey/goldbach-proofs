import GBLinnikSelbergFiniteMellin
import GBLinnikWeightedOffDiagonal

open Finset
open scoped ArithmeticFunction
noncomputable section
namespace GBLinnikSelbergOddCorrelationRaw

open GBLinnikMajorAnalyticCompactPrimePower GBLinnikMajorAnalyticCompactOddFrozen GBLinnikPrimePower
open GBLinnikSelbergFiniteMellin GBLinnikSelbergMainMass
open GBLinnikWeightedDiagonal GBLinnikWeightedOffDiagonal

theorem corr_le_mangoldt (N h : ℕ) (hh : h≤N) :
    GBLinnikWeightedCorrelation.corr N h ≤
      ∑ n ∈ GBLinnikSelbergFiniteMellin.support N h, Λ n * weightNat N h n * Λ (n+h) := by
  have he : ((GBLinnikWeightedCorrelation.support N).filter
        (fun n => n+h∈GBLinnikWeightedCorrelation.support N)) = GBLinnikSelbergFiniteMellin.support N h := by
    ext n
    unfold GBLinnikWeightedCorrelation.support GBLinnikSelbergFiniteMellin.support
    simp only [mem_filter,mem_Ico]
    omega
  unfold GBLinnikWeightedCorrelation.corr
  rw [← sum_filter,he]
  apply sum_le_sum
  intro n hn
  rw [GBLinnikWeightedOffDiagonal.coeff_product]
  have heq : GBLinnikWeightedOffDiagonal.taper N h n = weightNat N h n := by rfl
  rw [heq]
  have hp : oddPrimeLog (n+h)*oddPrimeLog n ≤ Λ (n+h)*Λ n :=
    mul_le_mul (oddPrimeLog_le_vonMangoldt _) (oddPrimeLog_le_vonMangoldt _)
      (oddPrimeLog_nonneg _) ArithmeticFunction.vonMangoldt_nonneg
  have hw : 0≤weightNat N h n := by
    unfold weightNat
    exact GBLinnikSelbergMainMass.taper_nonneg _ _
  exact (mul_le_mul_of_nonneg_right hp hw).trans_eq (by ring)

end GBLinnikSelbergOddCorrelationRaw
#print axioms GBLinnikSelbergOddCorrelationRaw.corr_le_mangoldt

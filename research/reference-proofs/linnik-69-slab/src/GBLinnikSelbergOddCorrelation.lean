import GBLinnikSelbergActualWeighted
import GBLinnikSelbergOddCorrelationRaw

open Finset
open scoped ArithmeticFunction
noncomputable section
namespace GBLinnikSelbergOddCorrelation

open GBLinnikSelbergActualWeighted GBLinnikSelbergAPCutoffCaps GBLinnikSelbergAPExplicit
open GBLinnikSelbergOddCorrelationRaw GBLinnikMajorAnalyticCompactPrimePower GBLinnikMajorAnalyticCompactOddFrozen
open GBLinnikSelbergFiniteMellin GBLinnikSelbergWeighted GBLinnikMajorAnalyticCompletedZeros
open GBLinnikSelbergMainMass

theorem odd_corr_at_cutoff {r : Row} (hr : r∈rows)
    {N h scale : ℕ} (hGRH : rightNonvanishing)
    (hN : 10^22≤N) (hh₀ : 0<h) (hh : h≤N) (hhmax : h≤2^144)
    (hδ : shift N h≤101/800) (hscale : 0<scale) (hrow : RatioRows scale r.z)
    {C : ℝ} (hC : 0<C) :
    GBLinnikWeightedCorrelation.corr N h / (C * shiftEuler r.z h * mainMass N h) ≤
      (Real.log N / (C*Gexact r.z)) *
        (1+((851/1000:ℝ)*((phiStarSet r.z).card:ℝ)^2*((r.cap:ℝ)*Real.sqrt N) +
          (r.z:ℝ)*Real.log N*Gexact r.z)/mainMass N h) := by
  have hF : 0≤shiftEuler r.z h := by
    unfold shiftEuler
    refine Finset.prod_nonneg fun p hp => ?_
    have hp2 : (2:ℝ)≤p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hi : 0≤1/((p:ℝ)-2) := one_div_nonneg.mpr (sub_nonneg.mpr hp2)
    linarith
  have hN' : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hE : 0<mainMass N h := by
    unfold mainMass
    rw [← mellin_one_re]
    exact effective_mellin_main_pos (by unfold shift; positivity) hδ hN'
  have hD : 0≤ C*shiftEuler r.z h*mainMass N h := mul_nonneg (mul_nonneg hC.le hF) hE.le
  exact (div_le_div_of_nonneg_right (corr_le_mangoldt N h hh) hD).trans
    (weighted_pairs_at_cutoff hr hGRH hN hh₀ hh hhmax hδ hscale hrow hC)

end GBLinnikSelbergOddCorrelation
#print axioms GBLinnikSelbergOddCorrelation.odd_corr_at_cutoff

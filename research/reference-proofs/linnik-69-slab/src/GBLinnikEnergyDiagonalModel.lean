import GBLinnikEnergySubtract
import GBLinnikMajorAnalyticCompactPhiCumulative
import GBLinnikMajorAnalyticCompactRemainingPerQ

open Finset
noncomputable section
namespace GBLinnikEnergyDiagonalModel
open GBLinnikEnergySubtract GBLinnikMajorAnalyticCompactGeometryPull
open GBLinnikMajorAnalyticCompactPhi GBLinnikMajorAnalyticCompactPhiCumulative
open GBLinnikMajorAnalyticCompactDiscrete (moebiusRatio)

theorem osc_zero {N : ℕ} (hN : 2<N) : osc N 0=1 := by
  obtain ⟨h1,h2⟩ := rho_correlation_loss hN 0
  norm_num at h1 h2
  unfold osc
  exact le_antisymm h1 h2

theorem model_diagonal (Q : ℕ) : signedModel Q 0 = ∑ q∈sqOdds Q, invPhi q := by
  unfold signedModel sqOdds
  rw [Finset.sum_filter]
  -- transfer odd denominators from the initial interval to Fin.
  have he (q : ℕ) (hq : 0<q) :
      ‖moebiusRatio q‖^2*(ram q (0:ℤ)).re =
        if Squarefree q then invPhi q else 0 := by
    by_cases hf : Squarefree q
    · have hφ : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
      have hR : ((reduced q).card:ℝ)=(q.totient:ℝ) := by
        simpa only [ram_at_zero,Complex.norm_natCast] using sqfreeRam_norm_zero hf
      rw [if_pos hf,sqfree_ratio_sq hf,ram_at_zero,Complex.natCast_re,hR,invPhi_apply]
      field_simp
    · simp [hf,moebiusRatio,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hf]
  let f := fun q : ℕ => ‖moebiusRatio q‖^2 * (ram q (0:ℤ)).re
  change (∑ j : Fin ((Q+1)/2), f (2*j.val+1)) = _
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => f (2*j+1))]
  apply Finset.sum_nbij' (fun j => 2*j+1) (fun n => n/2)
  · intro j hj
    have h := mem_range.mp hj
    exact odds_mem.mpr ⟨by omega,by omega,⟨j,by omega⟩⟩
  · intro n hn
    obtain ⟨h0,h1,⟨k,hk⟩⟩ := odds_mem.mp hn
    apply mem_range.mpr
    omega
  · intro j hj
    omega
  · intro n hn
    obtain ⟨_,_,⟨k,hk⟩⟩ := odds_mem.mp hn
    omega
  · intro j hj
    have hh := he (2*j+1) (by omega)
    simpa using hh

#print axioms model_diagonal
end GBLinnikEnergyDiagonalModel

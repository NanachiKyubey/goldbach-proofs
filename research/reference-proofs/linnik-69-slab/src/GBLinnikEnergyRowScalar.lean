import GBLinnikEnergyRowData
import GBLinnikEnergyDiagonalCharge

namespace GBLinnikEnergyRowData
open GBLinnikMajorAnalyticCompletedZeros GBLinnikEnergySubtract GBLinnikWeightedCorrelation

set_option maxHeartbeats 1200000 in
theorem diagonal_bound {N Q lo hi q : ℕ} (hG : rightNonvanishing) (hN : 10^22≤N)
    (hlo : 0<lo) (hLN : lo≤N) (hNH : N≤hi) (hQ : q≤Q) :
    (Real.log N - Real.log ((Q:ℝ)+1))/2+12*Real.log N/√(N:ℝ) ≤ (diag lo hi q:ℝ) := by
  have hlogN : Real.log (N:ℝ) ≤ ((ButheGridLog.logUpper hi 1:ℝ)/10^10) := by
    refine (Real.log_le_log (y:=(hi:ℝ)) (by exact_mod_cast (show 0<N by omega)) (by exact_mod_cast hNH)).trans ?_
    simpa only [ButheGridLog.scale,Nat.cast_pow,Nat.cast_ofNat] using (ButheGridLog.logNatBounds hi (by omega)).2
  have hlogQ : (ButheGridLog.logLower (q+1) 1:ℝ)/10^10 ≤ Real.log ((Q:ℝ)+1) := by
    have hx := (ButheGridLog.logNatBounds (q+1) (by omega)).1
    simp only [ButheGridLog.scale,Nat.cast_pow,Nat.cast_ofNat] at hx
    refine hx.trans ?_
    push_cast
    exact Real.log_le_log (by positivity) (by exact_mod_cast (Nat.succ_le_succ hQ))
  have hs0 : 0 < (lo.sqrt:ℝ) := by exact_mod_cast (Nat.sqrt_pos.mpr hlo)
  have hSq : (lo.sqrt:ℝ)≤Real.sqrt (N:ℝ) := by
    apply (Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr
    exact_mod_cast (Nat.sqrt_le' lo).trans hLN
  have hl0 : 0≤Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤N by omega))
  have hU := div_le_div_of_nonneg_left (a:=12*Real.log (N:ℝ)) (by positivity) hs0 hSq
  have hV := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogN (by norm_num : (0:ℝ)≤12)) hs0.le
  unfold diag
  push_cast
  linarith only [hU.trans hV,hlogN,hlogQ]

theorem diagonal_charge {N Q lo hi q : ℕ} (hG : rightNonvanishing) (hN : 10^22≤N)
    (hlo : 0<lo) (hLN : lo≤N) (hNH : N≤hi) (hQ : q≤Q) :
    corr N 0/((3/4:ℝ)*N)-signedModel Q 0*osc N 0 ≤ (diag lo hi q:ℝ) :=
  (GBLinnikEnergyDiagonalCharge.diagonal_le hG hN).trans (diagonal_bound hG hN hlo hLN hNH hQ)

#print axioms diagonal_charge
end GBLinnikEnergyRowData

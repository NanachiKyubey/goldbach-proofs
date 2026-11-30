import GBLinnikWeilIntegralData
import GBLinnikSmallPhysicalParameters
import GBLinnikWeilActualVarianceJensen

open Real
namespace GBLinnikWeilLastParameters
open GBLinnikSmallPhysicalParameters GBLinnikWeilPointData GBLinnikWeilIntegralWeights
open GBLinnikWeilAtanCertificate GBLinnikWeilLogWeight GBLinnikWeilActualArchimedean

theorem frozen_log {N : ℕ} (hN : (2^13-2)*2^61+4*10^18<N) : 51.11 ≤ log (Yof N) := by
  have p : exp (25.555:ℝ) ≤ (125430000000:ℝ) := by
    have h := GBLinnikWeilNumericalPoint.fast_checked (x:=25.555) (lo:=0) (hi:=125430000000)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact_mod_cast h.2
  have hp : exp (51.11:ℝ) ≤ (125430000000:ℝ)^2 := by
    rw [show (51.11:ℝ) = (2:ℕ)*(25.555:ℝ) by norm_num, exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le p 2
  have h' : (18888854245460153466880:ℕ) < N := by simpa using hN
  have hn : (18888854245460153466880:ℝ) < (N:ℝ) := by exact_mod_cast h'
  have hM : (125430000000:ℝ)^2 ≤ Yof N := by
    unfold Yof
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<6/5)).2
    exact (by norm_num : (125430000000:ℝ)^2*(6/5) ≤ 18888854245460153466880).trans hn.le
  exact (le_log_iff_exp_le ((exp_pos _).trans_le (hp.trans hM))).2 (hp.trans hM)

theorem row_U {u : ℝ} (hlo : 0.9502 ≤ u) (hhi : u ≤ 1) :
    1 ≤ 2*π/(u*(2.3:ℝ)^2) ∧ 2*π/(u*(2.3:ℝ)^2) ≤ 5/4 := by
  have hp : 0 < u*(2.3:ℝ)^2 := by positivity [show 0<u by linarith]
  constructor
  · apply (le_div_iff₀ hp).2
    norm_num at *
    nlinarith [Real.pi_gt_three]
  · apply (div_le_iff₀ hp).2
    norm_num at *
    nlinarith [Real.pi_lt_d6]

theorem row_b {u : ℝ} (hlo : 0 < u) (hhi : u ≤ 1) :
    log (u*2.3) + 5.69300021 - log (2*π) ≤ (4.68804:ℝ) := by
  have hπ : (0:ℝ) < 2*π := by positivity
  have hp : 0 < u*(2.3:ℝ) := by positivity
  have hval : u*2.3/(2*π) ≤ (0.3660565:ℝ) := by
    apply (div_le_iff₀ hπ).2
    norm_num at *
    nlinarith [Real.pi_gt_d6]
  have hh := log_upper_fast (x:=0.3660565) (h:= -1.004967)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hv := (log_le_log (div_pos hp hπ) hval).trans (by exact_mod_cast hh)
  rw [log_div hp.ne' hπ.ne'] at hv
  linarith only [hv]

theorem row_c : (π/(9/2))^2+9/4 ≤ (2.73739:ℝ) := by
  have hπ : π ≤ (3.1415927:ℝ) := by linarith [Real.pi_lt_d20]
  have h := pow_le_pow_left₀ (show 0≤π/(9/2) by positivity)
    (div_le_div_of_nonneg_right hπ (by norm_num : (0:ℝ)≤9/2)) 2
  exact (add_le_add h le_rfl).trans (by norm_num)

theorem row_rhs {N : ℕ} (hN : (2^13-2)*2^61+4*10^18<N) {u : ℝ}
    (hu : 0 < u) (hu' : u ≤ 1) (t : ℝ) :
    scriptRhs u 2.3 (9/2) 5.69300021 (log (Yof N)) t ≤ weight 4.68804 2.73739 51.11 t := by
  have ht := GBLinnikWeilIntegralParameters.weight_mono_params (row_b hu hu')
    (show 0 < (π/(9/2))^2+9/4 by positivity) row_c
    (by norm_num : (0:ℝ)<51.11) (frozen_log hN) t
  convert ht using 2
  unfold scriptRhs weight
  ring_nf

#print axioms frozen_log
#print axioms row_rhs
end GBLinnikWeilLastParameters

import GBLinnikMajorAnalyticPrimitiveLaplaceBudget
import GBLinnikCentralPrincipalBudget

open Real
namespace GBLinnikQuarterArcScalar
open GBLinnikSmallPhysicalParameters GBLinnikSmallScalar
open GBLinnikMajorAnalyticQuarterCert (pref)
noncomputable section

lemma pref_bound : pref ≤ 1.54 := by
  have h0 : 4/(2*π) ≤ (4/(2*3.14):ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [Real.pi_gt_d2])
  have h1 : √(√π) ≤ (1.34:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num,?_⟩
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_d6]⟩
  have h2 : 2/π ≤ (0.64:ℝ) := (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_d2])
  have h3 : (2/π)^(3/4:ℝ) ≤ (0.8:ℝ) := by
    calc
      _ ≤ (2/π)^(1/2:ℝ) := Real.rpow_le_rpow_of_exponent_ge (by positivity)
        (h2.trans (by norm_num)) (by norm_num)
      _ = √(2/π) := (Real.sqrt_eq_rpow _).symm
      _ ≤ _ := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [h2]⟩
  unfold pref
  have hh := mul_le_mul (mul_le_mul h0 h1 (by positivity) (by norm_num))
    (show 1+(2/π)^(3/4:ℝ) ≤ 1+0.8 by linarith only [h3]) (by positivity) (by norm_num)
  exact hh.trans (show (4/(2*3.14):ℝ)*1.34*(1+0.8)≤1.54 by norm_num)

lemma scale_cancel {Y : ℝ} (hY : 0<Y) : (Y⁻¹)^(-(1/4:ℝ)) = √(√Y) := by
  rw [Real.inv_rpow hY.le, Real.rpow_neg hY.le, inv_inv,
    Real.sqrt_eq_rpow (√Y), Real.sqrt_eq_rpow Y, ←Real.rpow_mul hY.le]
  norm_num

lemma shape_bound {Y w : ℝ} (_hY : 0<Y) {q : ℕ} [NeZero q]
    (hq : (q:ℝ) ≤ cD*√Y) (hw : |w| ≤ Umax q Y) :
    √(q:ℝ)*(1+√|w|) ≤ 3.18*√(√Y) := by
  have hqR : 0<(q:ℝ) := by exact_mod_cast NeZero.pos q
  have hQ : (q:ℝ)*|w| ≤ (2*π/cD)*√Y := by
    unfold Umax at hw
    rw [mul_comm]
    exact (le_div_iff₀ hqR).mp hw
  have hc : √cD ≤ (1.52:ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num [cD]⟩
  have hp : √(2*π/cD) ≤ (1.66:ℝ) := Real.sqrt_le_iff.mpr
    ⟨by norm_num, by unfold cD; linarith [Real.pi_lt_d6]⟩
  have h1 := Real.sqrt_le_sqrt hq
  rw [Real.sqrt_mul (by norm_num [cD])] at h1
  have h2 := Real.sqrt_le_sqrt hQ
  rw [Real.sqrt_mul hqR.le,Real.sqrt_mul (by unfold cD; positivity)] at h2
  have hA := mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg (√Y))
  have hB := mul_le_mul_of_nonneg_right hp (Real.sqrt_nonneg (√Y))
  rw [mul_add,mul_one]
  linarith only [h1,h2,hA,hB]

lemma log_control {Y w : ℝ} (_hY : 0<Y) {q d : ℕ} [NeZero q]
    (hd : 1≤d) (hdq : d≤q) (hq : (q:ℝ)≤cD*√Y) (hw : |w|≤Umax q Y) :
    Real.log ((d:ℝ)*(|w|+5)) ≤ (1/2:ℝ)*Real.log Y+3 := by
  have hqR : 0<(q:ℝ) := by exact_mod_cast NeZero.pos q
  have hQ : (q:ℝ)*|w| ≤ (2*π/cD)*√Y := by
    unfold Umax at hw
    rw [mul_comm]
    exact (le_div_iff₀ hqR).mp hw
  have h1 : (d:ℝ)*(|w|+5) ≤ 15*√Y := by
    have h2 := mul_le_mul_of_nonneg_right (show (d:ℝ)≤q by exact_mod_cast hdq)
      (by positivity : 0≤|w|+5)
    have h3 := mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ)≤5)
    have h4 := mul_le_mul_of_nonneg_right (show (2*π/cD+5*cD:ℝ)≤15 by
      unfold cD; linarith [Real.pi_lt_d6]) (Real.sqrt_nonneg Y)
    exact h2.trans (by nlinarith only [hQ,h3,h4])
  have h2 : Real.log (15:ℝ) ≤ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2.718) GBLinnikE2Scalar.e1_bounds.1 3
    apply (Real.log_le_iff_le_exp (by norm_num : 0<(15:ℝ))).mpr
    rw [show (3:ℝ)=(3:ℕ)*(1:ℝ) by norm_num, Real.exp_nat_mul]
    exact (show (15:ℝ)≤2.718^3 by norm_num).trans h
  have hd' : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have h3 := Real.log_le_log (by positivity : 0<(d:ℝ)*(|w|+5)) h1
  rw [Real.log_mul (by norm_num) (Real.sqrt_pos.2 _hY).ne',
    Real.sqrt_eq_rpow,Real.log_rpow _hY] at h3
  linarith

lemma frozen_quarter_floor {N : ℕ} (hN : (2^13-2)*2^61+4*10^18<N) :
    (310000:ℝ) ≤ √(√(Yof N)) := by
  have hY := GBLinnikCentralPrincipalGamma.physical_threshold hN
  have hY₀ : 0≤Yof N := (by norm_num : (0:ℝ)≤10^22).trans hY
  apply (Real.le_sqrt (by norm_num) (Real.sqrt_nonneg _)).mpr
  apply (Real.le_sqrt (by norm_num) hY₀).mpr
  exact (show ((310000:ℝ)^2)^2 ≤ (10:ℝ)^22 by norm_num).trans hY

#print axioms pref_bound
#print axioms shape_bound
#print axioms log_control
#print axioms frozen_quarter_floor
end
end GBLinnikQuarterArcScalar

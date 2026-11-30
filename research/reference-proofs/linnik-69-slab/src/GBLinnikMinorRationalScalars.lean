import GBLinnikMGlobConvolvedBudget
import GBLinnikMinorRationalCaps

open Real
namespace GBLinnikMinorRationalCaps
open GBLinnikMGlobPointwise GBLinnikSmallPhysicalParameters GBLinnikSmallScalar

private theorem log_a_lower : (0.18:ℝ) ≤ Real.log (6/5) := by
  let b : ℝ := 1.0114
  have hb : 0<b := by norm_num [b]
  have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hb) (by norm_num : (0:ℝ)≤16)
  have hm := Real.log_le_log (pow_pos hb 16) (show b^16 ≤ (6/5:ℝ) by norm_num [b])
  rw [Real.log_pow] at hm
  norm_num [b] at h hm
  linarith only [h,hm]

private theorem inv_a_power_upper : (5/6:ℝ)^(3/4:ℝ) ≤ 0.8722 := by
  have h : (((5/6:ℝ)^(3/4:ℝ))^4)=(5/6:ℝ)^3 := by
    rw [← Real.rpow_natCast, ←Real.rpow_mul (by norm_num : (0:ℝ)≤5/6)]
    norm_num
  apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num : (0:ℝ)≤0.8722) (by decide : (4:ℕ)≠0)).mp
  rw [h]
  norm_num

private theorem a_quarter_lower : (1.046:ℝ) ≤ (6/5:ℝ)^(1/4:ℝ) := by
  have h : (((6/5:ℝ)^(1/4:ℝ))^4)=(6/5:ℝ) := by
    rw [← Real.rpow_natCast, ←Real.rpow_mul (by norm_num : (0:ℝ)≤6/5)]
    norm_num
  apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ)≤1.046) (by positivity) (by decide : (4:ℕ)≠0)).mp
  rw [h]
  norm_num

theorem scale_bound {N : ℕ} (hN : (2^13-2)*2^61+4*10^18<N) (hmax : N≤2^143) :
    scale N ≤ (0.8722*0.9982:ℝ)*((N:ℝ)^(3/4:ℝ)*Real.log N) := by
  have hNp := N_pos_real hN
  have hY := physical_positive hN
  have hlogY := lower_log hN
  have hEq : Yof N = (5/6:ℝ)*(N:ℝ) := by unfold Yof; ring
  have he : Real.log (Yof N)=Real.log N-Real.log (6/5) := by
    unfold Yof
    rw [Real.log_div hNp.ne' (by norm_num)]
  have hL : Real.log N≤100 := by
    have h := Real.log_le_log hNp (by exact_mod_cast hmax : (N:ℝ)≤(2:ℝ)^143)
    rw [Real.log_pow] at h
    norm_num at h
    linarith only [h, Real.log_two_lt_d9]
  have h1 : (Yof N)^(3/4:ℝ) ≤ 0.8722*(N:ℝ)^(3/4:ℝ) := by
    rw [hEq,Real.mul_rpow (by norm_num) hNp.le]
    exact mul_le_mul_of_nonneg_right inv_a_power_upper (by positivity)
  have h2 : Real.log (Yof N) ≤ 0.9982*Real.log N := by
    rw [he]
    linarith only [hL,log_a_lower]
  unfold scale
  exact (mul_le_mul h1 h2 (by linarith) (by positivity)).trans_eq (by ring)

theorem largeCoef_bound {N : ℕ} (hN : (2^13-2)*2^61+4*10^18<N) :
    largeCoef N ≤ (0.00572:ℝ) := by
  have h := mul_le_mul (mul_le_mul_of_nonneg_left a_quarter_lower (by norm_num : (0:ℝ)≤25))
    (lower_log hN) (by norm_num : (0:ℝ)≤50) (by positivity)
  unfold largeCoef
  refine (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤299/40) (by norm_num) h).trans ?_
  norm_num

theorem shoulderCoef_bound {N : ℕ} (hN : (2^13-2)*2^61+4*10^18<N) :
    shoulderCoef N ≤ (0.0000002:ℝ) := by
  have hY := physical_positive hN
  have he : √(√(Yof N)) = (Yof N)^(1/4:ℝ) := by
    rw [Real.sqrt_eq_rpow (√(Yof N)),Real.sqrt_eq_rpow (Yof N),←Real.rpow_mul hY.le]
    norm_num
  have hroot := GBLinnikQuarterArcScalar.frozen_quarter_floor hN
  rw [he] at hroot
  have h := mul_le_mul (mul_le_mul (show (6:ℝ)≤2*π by linarith [Real.pi_gt_three]) hroot
    (by norm_num : (0:ℝ)≤310000) (by positivity)) (lower_log hN)
      (by norm_num : (0:ℝ)≤50) (by positivity)
  unfold shoulderCoef cD
  refine (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤7*(23/10)) (by norm_num) h).trans ?_
  norm_num

theorem tail_absolute {N : ℕ} (hN : (2^13-2)*2^61+4*10^18<N) :
    (2*Yof N)*(GBLinnikLaplaceTail.coeff (6/5)/(shiftCut N)^2) ≤ 100000000 := by
  have hNp := N_pos_real hN
  have hC : GBLinnikLaplaceTail.coeff (6/5)≤(3/5:ℝ) := by
    unfold GBLinnikLaplaceTail.coeff
    apply (mul_le_mul_of_nonneg_right _ (by norm_num : (0:ℝ)≤256/255)).trans (show (4.4/12:ℝ)*(256/255)≤3/5 by norm_num)
    exact div_le_div₀ (by norm_num) (by linarith [GBLinnikLaplaceTail.exp_six_fifths_le])
      (by norm_num) (by linarith [Real.pi_gt_three])
  rw [shiftCut_eq hN,div_pow,Real.sq_sqrt hNp.le]
  have he : (2*Yof N)*(GBLinnikLaplaceTail.coeff (6/5)/((N:ℝ)/10000^2)) =
      (500000000/3:ℝ)*GBLinnikLaplaceTail.coeff (6/5) := by
    unfold Yof
    field_simp [hNp.ne']
    <;> ring
  rw [he]
  exact (mul_le_mul_of_nonneg_left hC (by norm_num)).trans (by norm_num)

#print axioms scale_bound
#print axioms largeCoef_bound
#print axioms shoulderCoef_bound
#print axioms tail_absolute
end GBLinnikMinorRationalCaps

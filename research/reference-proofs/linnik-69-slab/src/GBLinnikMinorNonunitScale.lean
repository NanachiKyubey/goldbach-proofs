import GBLinnikMinorNonunitLaplace
import Mathlib.Analysis.Complex.ExponentialBounds

open Finset
open scoped BigOperators
noncomputable section

namespace GBLinnikMinorNonunitLaplace

theorem omega_le_two_log (q : ℕ) [NeZero q] : (q.primeFactors.card : ℝ) ≤ 2*Real.log q := by
  have h2n : 2^q.primeFactors.card ≤ q := by
    calc
      _ = ∏ _p ∈ q.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ q.primeFactors, p := Finset.prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ _ := Nat.le_of_dvd (NeZero.pos q) (Nat.prod_primeFactors_dvd q)
  have hlog := Real.log_le_log
    (show (0:ℝ) < (2:ℝ)^q.primeFactors.card by positivity)
    (show (2:ℝ)^q.primeFactors.card ≤ q by exact_mod_cast h2n)
  rw [Real.log_pow] at hlog
  have hlo : (1/2:ℝ)≤Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hA := mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg q.primeFactors.card)
  linarith

private theorem logY_ge_one {Y : ℝ} (hY : (10^22:ℝ) ≤ Y) : 1 ≤ Real.log Y := by
  have H : (2:ℝ)^2≤Y := by norm_num at hY ⊢; linarith
  have h := Real.log_le_log (by positivity : (0:ℝ)<(2:ℝ)^2) H
  rw [Real.log_pow] at h
  norm_num at h
  linarith [Real.log_two_gt_d9]

private theorem logY_le_quarter {Y : ℝ} (hY : (10^22:ℝ) ≤ Y) :
    Real.log Y ≤ (Y^(1/4:ℝ))/1000 := by
  let U := Y^(1/4:ℝ)
  let K : ℝ := 100000
  have hY0 : 0<Y := by linarith
  have hU : 0 < U := by dsimp [U]; positivity
  have hK : 0 < K := by norm_num [K]
  have hUp : U^4=Y := by
    dsimp only [U]
    rw [← Real.rpow_mul_natCast hY0.le]
    norm_num
  have hKU : K ≤ U := by
    by_contra! H
    have z := pow_lt_pow_left₀ H hU.le (by decide : (4:ℕ)≠0)
    rw [hUp] at z
    norm_num [K] at z
    linarith
  have log10 : Real.log 10 ≤ 4 := by
    have H := Real.log_le_log (by norm_num : (0:ℝ)<10)
      (by norm_num : (10:ℝ)≤(2:ℝ)^4)
    rw [Real.log_pow] at H
    norm_num at H
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hlogK : Real.log K ≤ 20 := by
    rw [show K = (10:ℝ)^5 by norm_num [K], Real.log_pow]
    norm_num
    linarith
  have E : Real.log Y = 4*(Real.log (U/K) + Real.log K) := by
    rw [← hUp, Real.log_pow, Real.log_div hU.ne' hK.ne']
    ring
  have hr := Real.log_le_sub_one_of_pos (div_pos hU hK)
  have kv : 1 ≤ U/K := (one_le_div hK).mpr hKU
  change Real.log Y ≤ U/1000
  rw [E]
  dsimp only [K] at hr kv hlogK
  linarith

theorem two_charges_scaled (q : ℕ) [NeZero q] {Y : ℝ} (hY : (10^22:ℝ) ≤ Y)
    (hq : (q:ℝ) ≤ (23/10:ℝ)*Real.sqrt Y) :
    2*(∑' n : ℕ, term q Y n) ≤ (1/10^13:ℝ)*Y^(3/4:ℝ)*Real.log Y := by
  have hY0 : 0<Y := by linarith
  have hs : (10^11:ℝ) ≤ Real.sqrt Y := by
    apply Real.le_sqrt_of_sq_le
    norm_num at hY ⊢
    exact hY
  have hqY : (q:ℝ)≤Y := calc
    _ ≤ _ := hq
    _ ≤ Real.sqrt Y * Real.sqrt Y := mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt hY0.le
  have hqlog := Real.log_le_log (show 0<(q:ℝ) by exact_mod_cast NeZero.pos q) hqY
  have hω : (q.primeFactors.card:ℝ) ≤ 2*Real.log Y := by
    linarith [omega_le_two_log q]
  let U := Y^(1/4:ℝ)
  have hU : 0 < U := by dsimp only [U]; positivity
  have hUge : 100000 ≤ U := by
    apply le_of_not_gt
    intro H
    have z := pow_lt_pow_left₀ H hU.le (by decide : (4:ℕ)≠0)
    have hz : U^4=Y := by
      dsimp only [U]
      rw [← Real.rpow_mul_natCast hY0.le]
      norm_num
    rw [hz] at z
    norm_num at hY z
    linarith
  have hlog1 := logY_ge_one hY
  have hlogPos : 0 ≤ Real.log Y := by linarith
  have hlog : Real.log Y ≤ U/1000 := logY_le_quarter hY
  have hY34 : Y^(3/4:ℝ) = Real.sqrt Y * U := by
    dsimp only [U]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hY0]
    norm_num
  calc
    _ ≤ 2*((q.primeFactors.card:ℝ)*(2*Real.log Y)+1) :=
      mul_le_mul_of_nonneg_left (tsum_bound q hY) (by positivity)
    _ ≤ 8*(Real.log Y)^2+2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hω hlogPos]
    _ ≤ ((8/1000:ℝ)+(2/100000:ℝ))*U*Real.log Y := by
      have hL := mul_le_mul_of_nonneg_right hlog hlogPos
      have hC := mul_le_mul hUge hlog1 (by norm_num : (0:ℝ)≤1) hU.le
      nlinarith only [hL,hC]
    _ ≤ _ := by
      rw [hY34]
      have H : (8/1000:ℝ)+(2/100000:ℝ) ≤ (1/10^13:ℝ)*Real.sqrt Y := by
        linarith
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_right H (mul_nonneg hU.le hlogPos)

#print axioms two_charges_scaled

end GBLinnikMinorNonunitLaplace

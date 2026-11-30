import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Real
noncomputable section
namespace GBLinnikSelbergAPTailAbsorb

private lemma log_ten : (2:ℝ)≤Real.log 10 ∧ Real.log 10≤3 := by
  have hh : Real.exp (2:ℝ) ≤ 10 := by
    rw [show (2:ℝ)=((2:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
    have h := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 2
    simpa using h.trans (by norm_num : (3:ℝ)^2≤10)
  have hh' : (10:ℝ)≤Real.exp 3 := by
    rw [show (3:ℝ)=((3:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤27/10)
      (show (27/10:ℝ)≤Real.exp 1 by linarith [Real.exp_one_gt_d9]) 3
    exact (by norm_num : (10:ℝ)≤(27/10)^3).trans h
  exact ⟨(Real.le_log_iff_exp_le (by norm_num)).mpr hh, (Real.log_le_iff_le_exp (by norm_num)).mpr hh'⟩

theorem log_large {x : ℝ} (hx : (10:ℝ)^22≤x) : 32≤Real.log x := by
  have h := Real.log_le_log (by norm_num : (0:ℝ)<10^22) hx
  rw [Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith [log_ten.1]

theorem absorb {x : ℝ} (hx : (10:ℝ)^22≤x) :
    108*x^(1/4:ℝ)*Real.log x ≤ (1/40)*Real.sqrt x := by
  let a : ℝ := (10:ℝ)^22
  have ha : 0<a := by norm_num [a]
  have hxp : 0<x := ha.trans_le hx
  let d : ℝ := a^(1/4:ℝ)
  let e : ℝ := x^(1/4:ℝ)
  have hd : 0<d := Real.rpow_pos_of_pos ha _
  have he : 0<e := Real.rpow_pos_of_pos hxp _
  have hk : (300000:ℝ)≤d := by
    have h := Real.rpow_le_rpow (show (0:ℝ)≤300000^4 by positivity)
      (show (300000:ℝ)^4≤a by norm_num [a]) (show (0:ℝ)≤1/4 by norm_num)
    rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity : (0:ℝ)≤300000)] at h
    norm_num at h
    norm_num [d,a]
    exact h
  have hda : d≤e := Real.rpow_le_rpow ha.le hx (by norm_num)
  let r := e/d
  have hr : 1≤r := (one_le_div hd).mpr hda
  have hrp : 0<r := zero_lt_one.trans_le hr
  have hlog : Real.log x = Real.log a+4*Real.log r := by
    unfold r d e
    rw [Real.log_div (Real.rpow_pos_of_pos hxp _).ne' (Real.rpow_pos_of_pos ha _).ne',
      Real.log_rpow hxp, Real.log_rpow ha]
    ring
  have hA : (44:ℝ)≤Real.log a ∧ Real.log a≤66 := by
    unfold a
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    constructor <;> linarith [log_ten.1,log_ten.2]
  have hlog' : Real.log x≤r*Real.log a := by
    have hL := Real.log_le_sub_one_of_pos hrp
    have hlin := mul_le_mul_of_nonneg_right (show (4:ℝ)≤Real.log a by linarith [hA.1])
      (sub_nonneg.mpr hr)
    nlinarith only [hlog,hL,hlin]
  have hK : 108*Real.log x ≤ (1/40)*e := by
    have hrn : 0≤r := hrp.le
    have h1 := mul_le_mul_of_nonneg_left hA.2 hrn
    have h2 : 108*66 ≤ (1/40:ℝ)*d := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hrn
    have hh : r*d=e := by unfold r; field_simp
    nlinarith only [hlog',h1,h3,hh]
  have hs : Real.sqrt x=e*e := by
    unfold e
    rw [← Real.rpow_add hxp,show (1/4:ℝ)+1/4=1/2 by norm_num,Real.sqrt_eq_rpow]
  rw [hs]
  change 108*e*Real.log x ≤ _
  nlinarith only [mul_le_mul_of_nonneg_right hK he.le]

end GBLinnikSelbergAPTailAbsorb
#print axioms GBLinnikSelbergAPTailAbsorb.absorb

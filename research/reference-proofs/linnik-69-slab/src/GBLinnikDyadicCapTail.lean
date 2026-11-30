import GBLinnikDyadicPaddedOverlay
import GBLinnikDyadicModelProfile

open Real
noncomputable section
namespace GBLinnikDyadicCapTail
open GBLinnikDyadicPaddedCaps

theorem coeff_le : GBLinnikLaplaceTail.coeff 0 ≤ 0.16 := by
  unfold GBLinnikLaplaceTail.coeff
  rw [Real.exp_zero]
  have h2 : (1+1:ℝ)/(4*π)≤(1+1)/(4*3.14) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [Real.pi_gt_d2])
  exact (mul_le_mul_of_nonneg_right h2 (by norm_num : (0:ℝ)≤256/255)).trans (by norm_num)

def T (r : ℝ) : ℝ := (6*(GBLinnikLaplaceTail.coeff 0)^2)/(5*r^5)/(3/4)

theorem T_nonneg {r : ℝ} (hr : 0≤r) : 0≤T r := by unfold T; positivity

theorem T_le_const {r : ℝ} (hr : 0<r) : T r≤(0.04096:ℝ)/r^5 := by
  have h := pow_le_pow_left₀ (GBLinnikLaplaceTail.coeff_pos 0).le coeff_le 2
  unfold T
  apply (le_div_iff₀ (show 0<r^5 by positivity)).2
  field_simp
  nlinarith only [h]

theorem tail_small {r : ℝ} (hr : (32:ℝ)≤r) : T r≤(1:ℝ)/25000^2 := by
  have hr0 : 0<r := by linarith
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤32) hr 5
  refine (T_le_const hr0).trans ?_
  refine (div_le_div_of_nonneg_left (by norm_num) (show (0:ℝ)<32^5 by norm_num) h).trans ?_
  norm_num

theorem tail_pole {a : Cap} (hδ : 32≤a.delta) : T a.delta≤(pole a:ℝ) := by
  let r : ℝ := a.delta
  have hr : 32≤r := by
    change (32:ℝ)≤(a.delta:ℝ)
    exact_mod_cast hδ
  have hr0 : 0<r := by linarith
  have he0 : 0 < 1-1/r^2 := sub_pos.mpr ((div_lt_one (by positivity)).2 (by nlinarith))
  have he : (1-1/r^2)^2≤1 := by
    have h : 1-1/r^2≤1 := sub_le_self _ (by positivity)
    simpa using pow_le_pow_left₀ he0.le h 2
  have hEt : 15*3.14^2*(1-1/r^2)^2*r^5 ≤ 15*3.14^2*r^5 := by
    have h := mul_le_mul_of_nonneg_left he (show (0:ℝ)≤15*3.14^2 by norm_num)
    have hh := mul_le_mul_of_nonneg_right h (show 0≤r^5 by positivity)
    simpa only [mul_one] using hh
  have hm := div_le_div_of_nonneg_left (show (0:ℝ)≤1.15*4 by norm_num)
    (show 0<15*3.14^2*(1-1/r^2)^2*r^5 by positivity) hEt
  have hL : (0.04096:ℝ)/r^5 ≤ 2*(1.15*4/(15*3.14^2*r^5)) := by
    field_simp
    norm_num
  apply (T_le_const hr0).trans (hL.trans _)
  unfold pole
  push_cast
  change 2*(1.15*4/(15*3.14^2*r^5)) ≤
    (2:ℝ)*(1.15*4/(15*3.14^2*(1-1/r^2)^2*r^5)+1/10^30)
  linarith only [hm]

theorem cross_to_overlay {x t : ℝ} (hx : 0≤x) (ht : 0≤t)
    (hX : x≤1) (hT : t≤(1:ℝ)/25000^2) :
    (√x+√t)^2 ≤ x+t+1/10000 := by
  have hsx : √x≤(1:ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num,by simpa using hX⟩
  have hst : √t≤(1/25000:ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num at hT ⊢; exact hT⟩
  nlinarith only [sq_sqrt hx,sq_sqrt ht,mul_le_mul hsx hst (Real.sqrt_nonneg _) (by norm_num : (0:ℝ)≤1)]

#print axioms tail_pole
#print axioms cross_to_overlay
end GBLinnikDyadicCapTail

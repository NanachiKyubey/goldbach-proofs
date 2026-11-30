import GBLinnikLaplaceTail
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

open MeasureTheory Set
namespace GBLinnikWeilExponentialTail

noncomputable def den (T : ℝ) := Real.sqrt (1+Real.exp (-2*Real.pi*T))

noncomputable def num (δ T : ℝ) :=
  Real.exp (-δ*T) + Real.exp (-(Real.pi-δ)*T)

noncomputable def envelope (δ T : ℝ) := num δ T / den T

theorem exp_two_pi_gt : 500 < Real.exp (2*Real.pi) := by
  have hpi : (25/8:ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d4]
  have he : (2.718:ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h6 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718) he.le 6
  rw [← Real.exp_nat_mul, mul_one] at h6
  have hq : (1.25:ℝ) ≤ Real.exp (1/4:ℝ) := by linarith [Real.add_one_le_exp (1/4:ℝ)]
  calc
    (500:ℝ) < (2.718:ℝ)^6*1.25 := by norm_num
    _ ≤ Real.exp (6:ℝ)*Real.exp (1/4:ℝ) :=
      mul_le_mul h6 hq (by norm_num) (Real.exp_nonneg _)
    _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)

theorem den_lower (T : ℝ) : 1 ≤ den T := by
  unfold den
  simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ 1+Real.exp (-2*Real.pi*T) from le_add_of_nonneg_right (Real.exp_nonneg _))

theorem den_upper {T : ℝ} (hT : 1 ≤ T) : den T ≤ 1.001 := by
  have h0 : Real.exp (-2*Real.pi*T) ≤ Real.exp (-(2*Real.pi)) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left hT (show 0 ≤ 2*Real.pi by positivity)
    linarith
  rw [Real.exp_neg] at h0
  have h1 : Real.exp (-2*Real.pi*T) ≤ 1/(500:ℝ) := h0.trans
    (by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) exp_two_pi_gt.le)
  unfold den
  refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
  linarith only [h1]

theorem num_pos (δ T : ℝ) : 0 < num δ T := by unfold num; positivity

theorem exp_pair (c T u : ℝ) :
    Real.exp (-c*(T+u)) + Real.exp (-c*(T-u)) =
      (2*Real.cosh (c*u))*Real.exp (-c*T) := by
  conv_lhs =>
    rw [show -c*(T+u)=(-c*T)+(-c*u) by ring,show -c*(T-u)=(-c*T)+(c*u) by ring]
  rw [Real.exp_add,Real.exp_add,Real.cosh_eq]
  ring

/-- Tail lower-convolution factor, directly for the joint-sign positive envelope.
The constant fourth-root prefactor may subsequently be multiplied on both sides. -/
theorem symmetric_pair_lower {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ Real.pi-δ)
    {T u : ℝ} (hu : 0 ≤ u) (hT : 1 ≤ T-u) :
    (2*Real.cosh (δ*u)/1.001)*envelope δ T ≤
      envelope δ (T+u) + envelope δ (T-u) := by
  have hTD : 1 ≤ T+u := by linarith
  have hden (t : ℝ) : 0 < den t := (by norm_num : (0:ℝ)<1).trans_le (den_lower t)
  have hAt : envelope δ T ≤ num δ T := by
    unfold envelope
    exact div_le_self (num_pos _ _).le (den_lower _)
  have hAdd (t : ℝ) (ht : 1≤t) : num δ t / 1.001 ≤ envelope δ t := by
    unfold envelope
    exact div_le_div_of_nonneg_left (num_pos _ _).le (hden t) (den_upper ht)
  have hc : Real.cosh (δ*u) ≤ Real.cosh ((Real.pi-δ)*u) := by
    apply Real.cosh_le_cosh.mpr
    rw [abs_of_nonneg (mul_nonneg hδ hu),
      abs_of_nonneg (mul_nonneg (hδ.trans hδ') hu)]
    exact mul_le_mul_of_nonneg_right hδ' hu
  have hPair : (2*Real.cosh (δ*u))*num δ T ≤ num δ (T+u)+num δ (T-u) := by
    unfold num
    rw [add_add_add_comm,exp_pair,exp_pair]
    have h := mul_le_mul_of_nonneg_right hc (Real.exp_nonneg (-(Real.pi-δ)*T))
    nlinarith only [h]
  calc
    _ ≤ (2*Real.cosh (δ*u)/1.001)*num δ T :=
      mul_le_mul_of_nonneg_left hAt (by positivity [Real.cosh_pos (δ*u)])
    _ = ((2*Real.cosh (δ*u))*num δ T)/1.001 := by ring
    _ ≤ (num δ (T+u)+num δ (T-u))/1.001 := div_le_div_of_nonneg_right hPair (by norm_num)
    _ ≤ _ := by rw [add_div]; exact add_le_add (hAdd _ hTD) (hAdd _ hT)

#print axioms symmetric_pair_lower
end GBLinnikWeilExponentialTail

import GBLinnikWeilMediumAnalytic

open Real MeasureTheory
namespace GBLinnikWeilMediumSharp
open GBLinnikSmallJoint GBLinnikSmallHNumeric GBLinnikSmallHIntegrals GBLinnikSmallHShape
open GBLinnikWeilAtanCertificate

theorem delta_inverse {U : ℝ} (hU : 6 ≤ U) : (delta U)⁻¹ ≤ 1.01*U := by
  have h0 : 0 < U := by linarith
  let x := U⁻¹
  have hx : 0 < x := inv_pos.mpr h0
  have hx1 : x ≤ (1/6:ℝ) := by
    simpa [x,one_div] using (inv_le_inv₀ h0 (by norm_num : (0:ℝ)<6)).2 hU
  have hp := (alternating_bounds hx.le (by linarith : x < 1) 1).1
  change atanSum x 2 ≤ Real.arctan x at hp
  have hp' : x-x^3/3 ≤ Real.arctan x := by
    norm_num [atanSum,term,Finset.sum_range_succ] at hp ⊢
    linarith
  have hsq := pow_le_pow_left₀ hx.le hx1 2
  have h := mul_le_mul_of_nonneg_right hsq hx.le
  have hh : (107/108:ℝ)*x ≤ delta U := by
    unfold delta
    rw [← Real.arctan_inv_of_pos h0]
    change _ ≤ Real.arctan x
    nlinarith only [hp',h]
  apply (inv_le_iff_one_le_mul₀ (delta_pos U)).2
  have hhh := mul_le_mul_of_nonneg_left hh (show 0≤(1.01:ℝ)*U by positivity)
  have hE : (1.01:ℝ)*U*((107/108)*x) = 1.01*(107/108) := by
    dsimp [x]
    field_simp
  rw [hE] at hhh
  linarith

theorem better_exp : Real.exp (-(1/2:ℝ)) ≤ 0.607 := by
  apply (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).mp
  rw [exp_sq_neg_half,← one_div]
  exact (div_le_iff₀ (Real.exp_pos 1)).2 (by linarith [Real.exp_one_gt_d9])

theorem sharp_moments {U : ℝ} (hU : 6 ≤ U) :
    (∫ t in Set.Ioi (0:ℝ), H (delta U) t) ≤ 1.481*√U ∧
    (∫ t in Set.Ioi (0:ℝ), t*H (delta U) t) ≤ 1.057*U*√U := by
  have hU₀ : 0 < U := by linarith
  have hδ := delta_pos U
  have hD := delta_inverse hU
  have hR : (√(delta U))⁻¹ ≤ (1.005:ℝ)*√U := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [inv_pow,mul_pow,Real.sq_sqrt hδ.le,Real.sq_sqrt hU₀.le]
    norm_num
    linarith
  have hR' : (delta U*√(delta U))⁻¹ ≤ 1.016*U*√U := by
    rw [mul_inv_rev]
    have hh := mul_le_mul hR hD (by positivity : 0 ≤ (delta U)⁻¹)
      (by positivity : 0 ≤ (1.005:ℝ)*√U)
    have he' : (1.005:ℝ)*√U*(1.01*U) = (1.01505:ℝ)*U*√U := by ring
    rw [he'] at hh
    exact hh.trans (by nlinarith only [mul_nonneg hU₀.le (Real.sqrt_nonneg U)])
  have hx : (2.449:ℝ) ≤ √U := (Real.le_sqrt (by norm_num) hU₀.le).2
    ((by norm_num : (2.449:ℝ)^2 ≤ 6).trans hU)
  have hx' : (14.694:ℝ) ≤ U*√U := by
    have hh := mul_le_mul hU hx (by norm_num : (0:ℝ)≤2.449) hU₀.le
    exact (show (14.694:ℝ) ≤ 6*2.449 by norm_num).trans hh
  have hm := ints_H_upper hδ (delta_le hU₀.le)
  have hπ : 2/Real.pi ≤ (0.637:ℝ) := by
    apply (div_le_iff₀ Real.pi_pos).2
    linarith [Real.pi_gt_d6]
  have hπ' : 4/Real.pi^2 ≤ (0.406:ℝ) := by
    apply (div_le_iff₀ (by positivity)).2
    have h0 : (3.14159:ℝ) ≤ π := by linarith [Real.pi_gt_d6]
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.14159) h0 2
    linarith
  constructor
  · have h := mul_le_mul better_exp hR (by positivity : 0≤(√(delta U))⁻¹)
      (by norm_num : (0:ℝ)≤0.607)
    refine hm.1.trans ?_
    rw [div_eq_mul_inv]
    linarith only [h,hπ,hx]
  · have h := mul_le_mul better_exp hR'
      (by positivity : 0≤(delta U*√(delta U))⁻¹) (by norm_num : (0:ℝ)≤0.607)
    refine hm.2.trans ?_
    rw [div_eq_mul_inv]
    nlinarith only [h,hπ',hx']

#print axioms sharp_moments
end GBLinnikWeilMediumSharp

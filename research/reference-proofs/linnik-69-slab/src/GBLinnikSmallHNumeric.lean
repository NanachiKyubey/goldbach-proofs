import GBLinnikSmallJoint
import GBLinnikSmallHIntegrals

open MeasureTheory Real Set
noncomputable section
namespace GBLinnikSmallHNumeric
open GBLinnikSmallHShape GBLinnikSmallHIntegrals GBLinnikSmallJoint GBLinnikSmallMomentsBase

lemma H_ints {d : ℝ} (hd : 0<d) (hd' : d≤Real.pi/2) :
    IntegrableOn (H d) (Ioi 0) ∧ IntegrableOn (fun t => t*H d t) (Ioi 0) := by
  have hP := P_ints hd hd'
  have hπ : 0<Real.pi/2 := by positivity
  have h₀ : IntegrableOn (fun t => P d t + Real.exp (- (Real.pi/2)*t)) (Ioi 0) :=
    hP.1.add (by simpa only [neg_mul] using integ_exp hπ 0)
  have h₁ : IntegrableOn (fun t => t*P d t + t*Real.exp (-(Real.pi/2)*t)) (Ioi 0) :=
    hP.2.add (by simpa only [neg_mul] using integ_texp hπ (b:=0) le_rfl)
  refine ⟨IntegrableOn.congr_fun h₀ ?_ measurableSet_Ioi, IntegrableOn.congr_fun h₁ ?_ measurableSet_Ioi⟩
  · intro t ht
    change P d t+Real.exp (-(Real.pi/2)*t)=H d t
    simp [H,max_eq_right (show 0≤t from ht.le)]
  · intro t ht
    change t*P d t + t*Real.exp (-(Real.pi/2)*t)=t*H d t
    simp [H,max_eq_right (show 0≤t from ht.le),mul_add]

lemma ints_H_upper {d : ℝ} (hd : 0<d) (hd' : d≤Real.pi/2) :
    (∫ t in Ioi 0, H d t) ≤ 2*Real.exp (-(1/2:ℝ))/√d+2/π ∧
    (∫ t in Ioi 0, t*H d t) ≤ (5/3)*Real.exp (-(1/2:ℝ))/(d*√d)+4/π^2 := by
  have hP := P_ints hd hd'
  have hπ : 0<π/2 := by positivity
  constructor
  · rw [setIntegral_congr_fun measurableSet_Ioi (g:=fun t => P d t+Real.exp (-((π/2)*t))) (by
      intro t ht
      simp [H,max_eq_right (Set.mem_Ioi.mp ht).le,neg_mul])]
    rw [integral_add hP.1 (integ_exp hπ 0),exp_tail_moment0 hπ]
    norm_num only [mul_zero,neg_zero,exp_zero]
    have hEq : 1/(π/2)=2/π := by ring
    rw [hEq]
    exact add_le_add_left (raw_bound0 hd hd') _
  · rw [setIntegral_congr_fun measurableSet_Ioi
      (g:=fun t => t*P d t+t*Real.exp (-((π/2)*t))) (by
        intro t ht
        simp [H,max_eq_right (Set.mem_Ioi.mp ht).le,mul_add,neg_mul])]
    rw [integral_add hP.2 (integ_texp hπ (b:=0) le_rfl),exp_tail_moment1 hπ]
    norm_num only [zero_div,zero_add,mul_zero,neg_zero,exp_zero,mul_one]
    have hEq : 1/(π/2)^2=4/π^2 := by ring
    rw [hEq]
    exact add_le_add_left (raw_bound1 hd hd') _

lemma delta_inv_bounds {U : ℝ} (hU : 290≤U) :
    (√(delta U))⁻¹ ≤ (101/100)*√U ∧
      (delta U*√(delta U))⁻¹ ≤ (101/100)*U*√U := by
  have hU0 : 0<U := by linarith
  have hD := delta_pos U
  have hD' := delta_ge hU0
  have ha : (delta U)⁻¹ ≤ U+1 := by
    apply (inv_le_iff_one_le_mul₀ hD).2
    have hU1 : 0<U+1 := by positivity
    have hh := (div_le_iff₀ hU1).1 hD'
    linarith
  have hB : (delta U)⁻¹ ≤ 1.004*U := by linarith
  have hr : (√(delta U))⁻¹ ≤ 1.004*√U := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [inv_pow,mul_pow,Real.sq_sqrt hD.le,Real.sq_sqrt hU0.le]
    linarith
  refine ⟨hr.trans (by linarith [Real.sqrt_nonneg U]),?_⟩
  rw [mul_inv_rev]
  have he := mul_le_mul hr hB (by positivity : 0≤(delta U)⁻¹) (by positivity : 0≤1.004*√U)
  calc
    _ ≤ (1.004*√U)*(1.004*U) := he
    _ ≤ _ := by nlinarith [mul_nonneg hU0.le (Real.sqrt_nonneg U)]

lemma exp_neg_half_le : Real.exp (-(1/2:ℝ))≤5/8 := by
  apply (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).mp
  rw [exp_sq_neg_half,←one_div]
  apply (div_le_iff₀ (Real.exp_pos 1)).2
  linarith [Real.exp_one_gt_d9]

theorem moments_small {U : ℝ} (hU : 290≤U) :
    (∫ t in Ioi 0, H (delta U) t) ≤ (101/80)*√U+2/3 ∧
    (∫ t in Ioi 0, t*H (delta U) t) ≤ (101/96)*U*√U+4/9 := by
  have hU0 : 0≤U := by linarith
  have h := ints_H_upper (delta_pos U) (delta_le hU0)
  have hB := delta_inv_bounds hU
  have hπ := Real.pi_gt_three
  constructor
  · refine h.1.trans (add_le_add ?_ (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hπ.le))
    rw [div_eq_mul_inv]
    have hh := mul_le_mul exp_neg_half_le hB.1 (by positivity : 0≤(√(delta U))⁻¹)
      (by norm_num : 0≤(5/8:ℝ))
    linarith only [hh]
  · refine h.2.trans (add_le_add ?_ (div_le_div_of_nonneg_left (by norm_num) (by norm_num) ?_))
    · rw [div_eq_mul_inv]
      have hh := mul_le_mul exp_neg_half_le hB.2 (inv_nonneg.mpr (mul_nonneg (delta_pos U).le (Real.sqrt_nonneg _)))
        (by norm_num : 0≤(5/8:ℝ))
      linarith only [hh]
    · have := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3) hπ.le 2
      norm_num at this ⊢
      exact this

#print axioms moments_small
end GBLinnikSmallHNumeric

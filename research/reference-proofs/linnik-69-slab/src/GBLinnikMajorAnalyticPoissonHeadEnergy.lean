import GBLinnikMajorAnalyticPoissonHead
import Mathlib.Analysis.Real.Pi.Bounds

open MeasureTheory Set Real
namespace GBLinnikMajorAnalyticPoissonHeadEnergy
noncomputable section

def headRadius : ℝ := √((Real.exp 1)^2-1)

lemma headRadius_nonneg : 0 ≤ headRadius := Real.sqrt_nonneg _
lemma headRadius_div_pi : headRadius / Real.pi ≤ 81/100 := by
  apply (div_le_iff₀ Real.pi_pos).mpr
  have hp : (81/100:ℝ)*Real.pi ≥ 81/100 * 3.14 :=
    mul_le_mul_of_nonneg_left Real.pi_gt_d2.le (by positivity)
  have he := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 2
  unfold headRadius
  exact (Real.sqrt_le_iff).mpr ⟨by positivity,by
    have hh := pow_le_pow_left₀ (by norm_num : 0≤(81/100:ℝ)*3.14) hp 2
    nlinarith only [he,hh]⟩

lemma head_param {u : ℝ} (hu : |u| ≤ headRadius) :
    0≤Real.log (1+u^2)/2 ∧ Real.log (1+u^2)/2≤1 := by
  constructor
  · have hm := Real.log_nonneg (show 1≤1+u^2 by linarith [sq_nonneg u])
    linarith
  · have he : 0≤(Real.exp 1)^2-1 := by
      nlinarith [Real.exp_one_gt_two]
    have hs := pow_le_pow_left₀ (abs_nonneg u) hu 2
    unfold headRadius at hs
    rw [sq_abs,Real.sq_sqrt he] at hs
    have hlog := Real.log_le_log (show 0<1+u^2 by positivity)
      (show 1+u^2≤(Real.exp 1)^2 by linarith)
    rw [Real.log_pow,Real.log_exp] at hlog
    norm_num at hlog
    linarith

/-- The exact symmetric low-angle range contributes at most 0.81 times the
squared packet bound after the 2π normalization. The optional angular
weight is absorbed by its elementary upper bound of one. -/
theorem normalized_head_energy (f : ℝ → ℝ) (H : ℝ)
    (hi : IntervalIntegrable f volume (-headRadius) headRadius)
    (h : ∀ u, |u|≤headRadius → f u≤H^2) :
    (∫ u in -headRadius..headRadius, f u)/(2*Real.pi) ≤ (81/100:ℝ)*H^2 := by
  have hx : -headRadius ≤ headRadius := by linarith [headRadius_nonneg]
  have hh : (∫ u in -headRadius..headRadius, f u) ≤ (2*headRadius)*H^2 := by
    calc
      _ ≤ ∫ _ in -headRadius..headRadius, H^2 := by
        apply intervalIntegral.integral_mono_on hx hi (continuous_const.intervalIntegrable _ _)
        intro u hu
        exact h u (abs_le.mpr hu)
      _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]; ring
  calc
    _ ≤ ((2*headRadius)*H^2)/(2*Real.pi) :=
      div_le_div_of_nonneg_right hh (by positivity)
    _ = (headRadius/Real.pi)*H^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right headRadius_div_pi (sq_nonneg _)

end
end GBLinnikMajorAnalyticPoissonHeadEnergy
#print axioms GBLinnikMajorAnalyticPoissonHeadEnergy.normalized_head_energy

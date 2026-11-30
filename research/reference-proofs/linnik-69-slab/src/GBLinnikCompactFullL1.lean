import GBLinnikMajorAnalyticCompactTransfer
import GBLinnikCompactL1Check
import GBLinnikCompactL1Sum
import GBLinnikCompactL1Integral

open MeasureTheory
open scoped FourierTransform
namespace GBLinnikCompactL1

/-- Numerically certified relaxed full mass of the exact transform. -/
theorem kernel_l1_numeric : (∫ v, ‖GBLinnikLaplaceTail.kernel (6/5) v‖) ≤ 2.081 :=
  full_l1_from_certificate checker_at tick_sum_bound

theorem fourier_l1_numeric :
    (∫ v, ‖𝓕 (GBLinnikMajorAnalyticFourierTaper.taper (6/5)) v‖) ≤ 2.081 := by
  simp_rw [GBLinnikMajorAnalyticCompactTransfer.fourier_eq_factored_kernel (6/5) _ (by norm_num)]
  exact kernel_l1_numeric

/-- For nonnegative terms, treating every contribution as L¹-dependent is
already conservative enough for a 10% squared budget, provided all other
constants (in particular the original Kχ) are kept fixed. -/
theorem l1_slack (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (2.081*A+B)^2 ≤ (11/10)*(2.006924*A+B)^2 := by
  have hr : (2.081:ℝ) = (2.081/2.006924)*2.006924 := by norm_num
  have hk : (1:ℝ) ≤ 2.081/2.006924 := by norm_num
  have h : 2.081*A+B ≤ (2.081/2.006924)*(2.006924*A+B) := by
    have hb := mul_le_mul_of_nonneg_right hk hB
    nlinarith only [hb,hr]
  refine (pow_le_pow_left₀ (by positivity) h 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

#print axioms fourier_l1_numeric
#print axioms l1_slack
end GBLinnikCompactL1

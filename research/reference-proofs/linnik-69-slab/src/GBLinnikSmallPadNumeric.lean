import GBLinnikSmallHNumeric
import GBLinnikSmallPadMoments

open MeasureTheory Real Set
noncomputable section
namespace GBLinnikSmallPadNumeric
open GBLinnikWeilSmallShift GBLinnikSmallJoint GBLinnikSmallHShape
open GBLinnikSmallHNumeric GBLinnikSmallPadMoments

def M0 (U S : ℝ) : ℝ := ∫ t in Ioi 0, pad (H (delta U)) S t
def M1 (U S : ℝ) : ℝ := ∫ t in Ioi 0, t*pad (H (delta U)) S t

lemma padded_integrals {U S : ℝ} (hU : 290≤U) (hS : 0≤S) :
    IntegrableOn (pad (H (delta U)) S) (Ioi 0) ∧
    IntegrableOn (fun t => t*pad (H (delta U)) S t) (Ioi 0) ∧
    M0 U S ≤ (101/80)*√U+2/3+S*2.3 ∧
    M1 U S ≤ (101/96)*U*√U+4/9 + S*((101/80)*√U+2/3) + S^2/2*2.3 := by
  have hδ := delta_pos U
  have hd := delta_le (by linarith : 0≤U)
  have hM := H_ints hδ hd
  have hP := moment_pair _ (H_cont hδ hd) hM.1 hM.2 hS
  have h := moments_small hU
  have hz : H (delta U) 0 ≤ 2.3 := by linarith [H_zero hδ]
  refine ⟨hP.1,hP.2.1,?_,?_⟩
  · unfold M0
    rw [hP.2.2.1]
    exact add_le_add h.1 (mul_le_mul_of_nonneg_left hz hS)
  · unfold M1
    rw [hP.2.2.2]
    exact add_le_add (add_le_add h.2 (mul_le_mul_of_nonneg_left h.1 hS))
      (mul_le_mul_of_nonneg_left hz (by positivity))

lemma bounds_21 {U S : ℝ} (hU : 290≤U) (hS : 0≤S) (hS' : S≤2.1) :
    M0 U S≤1.6*√U ∧ M1 U S≤1.1*U*√U := by
  have h := padded_integrals hU hS
  have h0 : 17≤√U := (Real.le_sqrt (by norm_num) (by linarith)).2 (by linarith)
  have hS2 := pow_le_pow_left₀ hS hS' 2
  have hS0 := mul_le_mul_of_nonneg_right hS' (show 0≤(101/80)*√U+2/3 by positivity)
  have hP := mul_le_mul_of_nonneg_right hU (Real.sqrt_nonneg U)
  constructor
  · linarith [h.2.2.1]
  · nlinarith only [h.2.2.2,hS2,hS0,hP,h0]

lemma bounds_8_mid {U : ℝ} (hU : 290≤U) :
    M0 U 8≤2.4*√U ∧ M1 U 8≤1.125*U*√U := by
  have h := padded_integrals (S:=8) hU (by norm_num)
  have h0 : 17≤√U := (Real.le_sqrt (by norm_num) (by linarith)).2 (by linarith)
  have hP := mul_le_mul_of_nonneg_right hU (Real.sqrt_nonneg U)
  constructor
  · linarith [h.2.2.1]
  · nlinarith only [h.2.2.2,hP,h0]

lemma bounds_8_far {U : ℝ} (hU : 1000000≤U) :
    M0 U 8≤1.3*√U ∧ M1 U 8≤1.1*U*√U := by
  have h := padded_integrals (S:=8) (show 290≤U by linarith) (by norm_num)
  have h0 : 1000≤√U := (Real.le_sqrt (by norm_num) (by linarith)).2 (by linarith)
  have hP := mul_le_mul_of_nonneg_right hU (Real.sqrt_nonneg U)
  constructor
  · linarith [h.2.2.1]
  · nlinarith only [h.2.2.2,hP,h0]

#print axioms padded_integrals
#print axioms bounds_21
#print axioms bounds_8_mid
#print axioms bounds_8_far
end GBLinnikSmallPadNumeric

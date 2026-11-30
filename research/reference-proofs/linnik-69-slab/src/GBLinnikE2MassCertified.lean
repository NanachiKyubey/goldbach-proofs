import GBLinnikE2Mass
import GBLinnikE2Scalar
import GBLinnikWeilAtanCertificate
import GBLinnikWeilExpCertificate

open Real
namespace GBLinnikE2MassCertified
open GBLinnikE2Mass
open GBLinnikWeilAtanCertificate (grid_point_bound)
open GBLinnikWeilExpCertificate (logFromChecked)

lemma atan_half : 0.463 ≤ Real.arctan (1/2) := by
  have h := (grid_point_bound (x := 1/2) (l := 0.463) (h := 0.464)
    (by decide +kernel) 4 (by decide +kernel) (by decide +kernel)).1
  norm_num at h ⊢
  exact h

lemma atan_two : 1.107 ≤ Real.arctan 2 := by
  have h := (grid_point_bound (x := 2) (l := 1.107) (h := 1.108)
    (by decide +kernel) 5 (by decide +kernel) (by decide +kernel)).1
  norm_num at h ⊢
  exact h

lemma atan_five : 1.373 ≤ Real.arctan 5 := by
  have h := (grid_point_bound (x := 5) (l := 1.373) (h := 1.374)
    (by decide +kernel) 4 (by decide +kernel) (by decide +kernel)).1
  norm_num at h ⊢
  exact h

lemma log_quarter_plus_one : Real.log (5/4) ≤ 0.224 := by
  have h := (logFromChecked (x := 5/4) (l := 0.223) (h := 0.224)
      (nl := 10) (ml := 1) (nh := 10) (mh := 1)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).2
  norm_num at h ⊢
  exact h

lemma log_five : Real.log 5 ≤ 1.61 := by
  have h := (logFromChecked (x := 5) (l := 1.609) (h := 1.61)
      (nl := 10) (ml := 2) (nh := 10) (mh := 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).2
  norm_num at h ⊢
  exact h

lemma log_twenty_six : Real.log 26 ≤ 3.26 := by
  have h := (logFromChecked (x := 26) (l := 3.258) (h := 3.26)
      (nl := 10) (ml := 4) (nh := 10) (mh := 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).2
  norm_num at h ⊢
  exact h

private lemma compare {x y L T : ℝ} (hT : 0 < T) (hx : 0 ≤ x)
    (h : x*3.142 ≤ 2*(y-(2/T)*L)) :
    x ≤ (2/Real.pi)*(y-(2/T)*L) := by
  have hp : Real.pi ≤ 3.142 := Real.pi_lt_d6.le.trans (by norm_num)
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ Real.pi_pos).2 ((mul_le_mul_of_nonneg_left hp hx).trans h)

theorem mass_ge_small {T : ℝ} (hT : Real.exp 1 ≤ T) : 0.18 ≤ mass T := by
  have h0 : (8/3:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  apply (mass_mono (show (0:ℝ) < 8/3 by norm_num) (h0.trans hT)).trans'
  apply (mass_lower (T := (8/3:ℝ)) (h := 1) (by norm_num) (by norm_num)).trans'
  apply compare (by norm_num) (by norm_num)
  have he : (1+(1:ℝ)^2/4) = 5/4 := by norm_num
  rw [he]
  linarith [atan_half, log_quarter_plus_one]

theorem mass_ge_medium {T : ℝ} (hT : 8 ≤ T) : 0.44 ≤ mass T := by
  apply (mass_mono (show (0:ℝ) < 8 by norm_num) hT).trans'
  apply (mass_lower (T := 8) (h := 4) (by norm_num) (by norm_num)).trans'
  apply compare (by norm_num) (by norm_num)
  have he : (1+(4:ℝ)^2/4) = 5 := by norm_num
  have hh : (4:ℝ)/2 = 2 := by norm_num
  rw [he,hh]
  linarith [atan_two, log_five]

theorem mass_ge_large {T : ℝ} (hT : 22 ≤ T) : 0.68 ≤ mass T := by
  apply (mass_mono (show (0:ℝ) < 22 by norm_num) hT).trans'
  apply (mass_lower (T := 22) (h := 10) (by norm_num) (by norm_num)).trans'
  apply compare (by norm_num) (by norm_num)
  have he : (1+(10:ℝ)^2/4) = 26 := by norm_num
  have hh : (10:ℝ)/2 = 5 := by norm_num
  rw [he,hh]
  linarith [atan_five, log_twenty_six]

#print axioms mass_ge_small
#print axioms mass_ge_medium
#print axioms mass_ge_large
end GBLinnikE2MassCertified

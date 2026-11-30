import GBLinnikNormalize
import Mathlib.Tactic.IntervalCases

namespace GBLinnikUpper
open Finset GBLinnikBad GBLinnikSlabs GBLinnikNormalize

noncomputable def coeff (d r : ℕ) : ℝ :=
  (d.choose r : ℝ) * (1/5:ℝ)^r / (4/5:ℝ)^d

noncomputable def remainderMajorant (d : ℕ) : ℝ :=
  ∑ i ∈ range d, coeff d (i+1) * (badCount (12-(i+1)) 24 : ℝ) /
     (69 : ℝ)^((12-(i+1))-2)

private theorem bad_2 : badCount 2 24 = 13 := by
  rw [← badFast_eq]
  decide +kernel
private theorem bad_3 : badCount 3 24 = 35 := by
  rw [← badFast_eq]
  decide +kernel
private theorem bad_4 : badCount 4 24 = 70 := by
  rw [← badFast_eq]
  decide +kernel
private theorem bad_5 : badCount 5 24 = 117 := by
  rw [← badFast_eq]
  decide +kernel
private theorem bad_6 : badCount 6 24 = 159 := by
  rw [← badFast_eq]
  decide +kernel
private theorem bad_7 : badCount 7 24 = 148 := by
  rw [← badFast_eq]
  decide +kernel
private theorem bad_8 : badCount 8 24 = 101 := by
  rw [← badFast_eq]
  decide +kernel
private theorem bad_9 : badCount 9 24 = 46 := by
  rw [← badFast_eq]
  decide +kernel
private theorem bad_10 : badCount 10 24 = 11 := by
  rw [← badFast_eq]
  decide +kernel
private theorem bad_11 : badCount 11 24 = 1 := by
  rw [← badFast_eq]
  decide +kernel
-- d = 7: upper bound coefficient approximately 4.001311041413781e-08
private theorem majorant_7 : remainderMajorant 7 ≤ (1/10000 : ℝ) := by
  norm_num [remainderMajorant, Finset.sum_range_succ, coeff, Nat.choose, bad_2, bad_3, bad_4, bad_5, bad_6, bad_7, bad_8, bad_9, bad_10, bad_11]
-- d = 8: upper bound coefficient approximately 5.273986954857241e-07
private theorem majorant_8 : remainderMajorant 8 ≤ (1/10000 : ℝ) := by
  norm_num [remainderMajorant, Finset.sum_range_succ, coeff, Nat.choose, bad_2, bad_3, bad_4, bad_5, bad_6, bad_7, bad_8, bad_9, bad_10, bad_11]
-- d = 9: upper bound coefficient approximately 5.9924803079390635e-06
private theorem majorant_9 : remainderMajorant 9 ≤ (1/10000 : ℝ) := by
  norm_num [remainderMajorant, Finset.sum_range_succ, coeff, Nat.choose, bad_2, bad_3, bad_4, bad_5, bad_6, bad_7, bad_8, bad_9, bad_10, bad_11]
-- d = 10: upper bound coefficient approximately 5.8406439595802335e-05
private theorem majorant_10 : remainderMajorant 10 ≤ (1/10000 : ℝ) := by
  norm_num [remainderMajorant, Finset.sum_range_succ, coeff, Nat.choose, bad_2, bad_3, bad_4, bad_5, bad_6, bad_7, bad_8, bad_9, bad_10, bad_11]

theorem majorant_upper (d : ℕ) (hd : 7 ≤ d) (hD : d ≤ 10) :
    remainderMajorant d ≤ (1/10000 : ℝ) := by
  interval_cases d
  · exact majorant_7
  · exact majorant_8
  · exact majorant_9
  · exact majorant_10

end GBLinnikUpper
#print axioms GBLinnikUpper.majorant_upper


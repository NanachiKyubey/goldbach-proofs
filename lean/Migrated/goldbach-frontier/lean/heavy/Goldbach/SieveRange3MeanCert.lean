import Goldbach.SieveRange3MeanCertAuxSums
import Goldbach.SieveRange3MeanCertAuxRounding

namespace Goldbach

open SieveRange3MeanCert

theorem sr3_midpoint_certificate_of : sr3_midpoint_certificate :=
  ⟨gridValue, gridValue_ok, frozenSums.1.ge, frozenSums.2.le⟩

private lemma sum_lower {α : Type*} (xs : List α) {f e g : α → ℝ} {c : ℝ}
    (h : ∀ b ∈ xs, f b - c*e b ≤ g b) :
    (xs.map f).sum - c*(xs.map e).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    simp only [List.map_cons, List.sum_cons, mul_add]
    linarith only [ha, ht]

theorem sr3_mean_certificate_of (hDelay : sr3_delay) : sr3_mean_certificate := by
  obtain ⟨z, hz, hMid, hErr⟩ := sr3_midpoint_certificate_of
  have hBase : (z 15360 : ℝ)/10^12 - 2/10^6 ≤ sr3F 1 := by
    have h := grid_approx_error hDelay hz (i := 15360) (by decide) (by decide)
    have hLast : SieveRange3MeanCert.gridPoint 15360 = 1 := by norm_num [SieveRange3MeanCert.gridPoint]
    rw [gridApprox, hLast, mul_one] at h
    linarith only [(abs_le.mp h).1]
  have hSum := sum_lower sr3MarkBoxes (fun b hb => marked_box_lower hDelay hz (b := b) hb)
  have hSumMid : (sr3MarkBoxes.map fun b => (sr3MidTerm z b : ℝ)/10^12).sum =
      ((sr3MarkBoxes.map (sr3MidTerm z)).sum : ℝ)/10^12 := by
    simp only [Int.cast_list_sum, List.map_map, Function.comp_def, div_eq_mul_inv, List.sum_map_mul_right]
  have hSumErr : (sr3MarkBoxes.map boxBudget).sum = ((sr3MarkBoxes.map sr3ErrorTerm).sum : ℝ)/10^8 := by
    change (sr3MarkBoxes.map fun b => (sr3ErrorTerm b : ℝ)/10^8).sum = _
    simp only [Nat.cast_list_sum, List.map_map, Function.comp_def,
      div_eq_mul_inv, List.sum_map_mul_right]
  rw [hSumMid, hSumErr] at hSum
  have hMid' : (983074972 : ℝ) ≤ (z 15360 : ℝ) + ((sr3MarkBoxes.map (sr3MidTerm z)).sum : ℝ) := by
    exact_mod_cast hMid
  have hErr' : ((sr3MarkBoxes.map sr3ErrorTerm).sum : ℝ) ≤ 185986027 := by exact_mod_cast hErr
  have hScaleMid := div_le_div_of_nonneg_right hMid' (by norm_num : (0 : ℝ) ≤ 10^12)
  rw [add_div] at hScaleMid
  have hScaleErr := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hErr' (by norm_num : (0 : ℝ) ≤ 10^8))
    (by norm_num [boxRemainder] : 0 ≤ boxRemainder + 2/10^6)
  change (1:ℝ)/1250 ≤ sr3F 1 + (sr3MarkBoxes.map fun b => boxCoeff b * sr3IntBox sr3F b 1).sum
  calc
    _ ≤ 983074972/10^12 - 2/10^6 - (boxRemainder + 2/10^6)*(185986027/10^8) := by
      norm_num [boxRemainder]
    _ ≤ _ := by linarith only [hBase, hSum, hScaleMid, hScaleErr]

end Goldbach

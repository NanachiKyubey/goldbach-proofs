import Goldbach.PowerSavingDefs
import Goldbach.ProgressionAuxWeights

namespace Goldbach

open Finset
open scoped Classical

/-- Uniform pointwise and total variation bounds for the model weights. -/
theorem ps_model_weights_of : ps_model_weights := by
  intro R _hR
  suffices h : ∀ d, |modelWeight R d| ≤ weightBound R from
    ⟨h, ModelCount.sum_abs_weight_le R (weightBound R) h⟩
  intro d
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [modelWeight, weightBound]
    positivity
  by_cases hdR : d ≤ R
  · let logR := 1 + Real.log (R : ℝ)
    have hlogR : 0 ≤ logR := by dsimp [logR]; positivity
    have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hterm (q : ℕ) (hq : q ∈ (Icc 1 R).filter (fun q => d ∣ q)) :
        |Progression.muR q * Progression.muR (q / d) / (q.totient : ℝ)| ≤
          (3 * logR) * (q : ℝ)⁻¹ := by
      obtain ⟨hq1, hqR⟩ := mem_Icc.mp (mem_filter.mp hq).1
      have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
      have hφ : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
      have hscale : Progression.rowScale q ≤ 3 * logR := by
        have hlog := Real.log_le_log hqpos (Nat.cast_le.mpr hqR)
        exact (Progression.rowScale_le q hq1).trans (by dsimp [logR]; linarith)
      rw [abs_div, abs_mul, abs_of_pos hφ]
      calc
        _ ≤ 1 / (q.totient : ℝ) := div_le_div_of_nonneg_right
          (mul_le_one₀ (Progression.abs_muR_le_one q) (abs_nonneg _)
            (Progression.abs_muR_le_one (q / d))) hφ.le
        _ = Progression.rowScale q * (q : ℝ)⁻¹ := by
          unfold Progression.rowScale
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hscale (by positivity)
    have hharm := ModelCount.sum_inv_multiples_le R d hd hdR
    unfold modelWeight
    rw [abs_mul, abs_of_pos hdpos]
    calc
      _ ≤ (d : ℝ) * ∑ q ∈ (Icc 1 R).filter (fun q => d ∣ q),
          (3 * logR) * (q : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hterm)) hdpos.le
      _ ≤ (d : ℝ) * ((3 * logR) * ((d : ℝ)⁻¹ * logR)) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hharm (by positivity)) hdpos.le
      _ = weightBound R := by
        unfold weightBound
        dsimp [logR]
        field_simp
  · have hempty : (Icc 1 R).filter (fun q => d ∣ q) = ∅ := by
      refine filter_eq_empty_iff.mpr fun q hq hdiv => hdR ?_
      obtain ⟨hq1, hqR⟩ := mem_Icc.mp hq
      exact (Nat.le_of_dvd hq1 hdiv).trans hqR
    rw [modelWeight, hempty, sum_empty, mul_zero, abs_zero, weightBound]
    positivity

end Goldbach

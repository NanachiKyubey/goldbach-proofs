import GBLinnikWeilDigammaPair
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Real MeasureTheory
namespace GBLinnikWeilLogIntegrable
open GBLinnikWeilDigammaPair

lemma log_le_four_rpow {x : ℝ} (hx : 0 < x) : Real.log x ≤ 4*x^(1/4:ℝ) := by
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (1/4:ℝ))
  rw [Real.log_rpow hx] at h
  linarith

lemma log_weight_le (σ c t : ℝ) (hc : 0 < c) :
    B σ c t ≤ ((1+c⁻¹)*(1+4*(|σ/2-1|+3)^(1/4:ℝ))+c⁻¹) *
      (1+t^2)^(1/4:ℝ) := by
  let A := |σ/2-1|+3
  let x := 1+t^2
  have hA : 0 < A := by unfold A; positivity
  have hx : 1 ≤ x := by unfold x; linarith [sq_nonneg t]
  have hxp : 0 < x := by linarith
  have ht : |t| ≤ x := by
    unfold x
    rw [← sq_abs]
    nlinarith [sq_nonneg (|t|-1/2)]
  have hg : |σ/2-1|+|t|/2+2 ≤ A*x := by
    have hk := mul_le_mul_of_nonneg_left hx (abs_nonneg (σ/2-1))
    unfold A
    nlinarith
  have hl :
      Real.log (|σ/2-1|+|t|/2+2) ≤ 4*(A^(1/4:ℝ)*x^(1/4:ℝ)) := by
    apply (log_le_four_rpow (by positivity)).trans
    rw [← Real.mul_rpow hA.le hxp.le]
    gcongr
  have hp : 1 ≤ x^(1/4:ℝ) := Real.one_le_rpow hx (by norm_num)
  have hk := mul_le_mul_of_nonneg_left
      (show 1+Real.log (|σ/2-1|+|t|/2+2) ≤ (1+4*A^(1/4:ℝ))*x^(1/4:ℝ) by linarith)
      (show 0 ≤ 1+c⁻¹ by positivity)
  have hi := mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr hc.le)
  change (1+c⁻¹)*(1+Real.log (|σ/2-1|+|t|/2+2))+c⁻¹ ≤ _
  change _ ≤ ((1+c⁻¹)*(1+4*A^(1/4:ℝ))+c⁻¹)*x^(1/4:ℝ)
  linarith only [hk, hi]

theorem log_integrable (J : ℝ → ℂ) (hm : AEStronglyMeasurable J) (σ c C : ℝ) (hc : 0 < c)
    (hC : 0 ≤ C) (hdec : ∀ t, ‖J t‖ ≤ C*(1+t^2)⁻¹) :
    Integrable (fun t => ‖J t‖ * B σ c t) := by
  let A := (1+c⁻¹)*(1+4*(|σ/2-1|+3)^(1/4:ℝ))+c⁻¹
  have hA : 0 ≤ A := by unfold A; positivity
  have hi : Integrable (fun t : ℝ => (1+t^2)^(-3/4:ℝ)) := by
    have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 3/2) (by simp; norm_num)
    convert h using 1
    funext t
    simp [Real.norm_eq_abs, sq_abs]
    norm_num
  refine (hi.const_mul (C*A)).mono (hm.norm.mul ?_) ?_
  · unfold B
    apply Continuous.aestronglyMeasurable
    fun_prop (disch := intro t; positivity)
  · apply Filter.Eventually.of_forall
    intro t
    have hB : 0 ≤ B σ c t := by
      unfold B
      apply add_nonneg (mul_nonneg (by positivity) (by
        have hlog : 0 ≤ Real.log (|σ/2-1|+|t|/2+2) := by
          apply Real.log_nonneg
          linarith [abs_nonneg (σ/2-1), abs_nonneg t]
        linarith)) (by positivity)
    have hx : 0 < 1+t^2 := by positivity
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hB),
      Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ (C*(1+t^2)⁻¹)*(A*(1+t^2)^(1/4:ℝ)) :=
        mul_le_mul (hdec t) (log_weight_le σ c t hc) hB (by positivity)
      _ = (C*A)*(1+t^2)^(-3/4:ℝ) := by
        rw [show (C*(1+t^2)⁻¹)*(A*(1+t^2)^(1/4:ℝ)) =
          (C*A)*((1+t^2)⁻¹*(1+t^2)^(1/4:ℝ)) by ring,
          ← Real.rpow_neg_one, ← Real.rpow_add hx]
        norm_num

#print axioms log_integrable
end GBLinnikWeilLogIntegrable

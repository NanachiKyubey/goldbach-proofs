import Goldbach.SieveRangeClosingAuxCommon
import Goldbach.PowerSavingRankRange

/-! A finite negative-frequency window bounds the square mass of a set of witnesses. -/

namespace Goldbach

open Finset PowerSavingRankRange SieveRangeClosing
open scoped Classical

noncomputable section

/-- The step-window estimate retains the endpoint term even if the window has length one. -/
theorem sr_window_mass_of : sr_window_mass := by
  intro H
  obtain ⟨C, hC, hstep⟩ := ps_step_window_of H
  refine ⟨256 * C, by positivity, ?_⟩
  intro X d hX hd hdX w G Z _ _ hG hcomp
  let E := srWitness X G d w
  let length := rankWindowLength X d w
  let z := max w ((d : ℝ) / x X)
  let K (α : ℝ) := stepError X d α * negativeBlock length ((d : ℝ) * α)
  obtain ⟨hlen, hspan, hinv, hcap⟩ := rankWindowLength_bounds (by omega) hd hdX w
  have hl : 0 < (length : ℝ) := Nat.cast_pos.mpr hlen
  have hx := x_pos hX
  have hL := L_pos X
  have hz : 0 < z := (div_pos (Nat.cast_pos.mpr hd) hx).trans_le (le_max_right _ _)
  have hgrid : E ⊆ grid (P X) := (filter_subset _ _).trans hG
  have hpoint (k : ℕ) (hk : k ∈ E) :
      (length : ℝ) ^ 2 * ‖Z (α_k X k)‖ ^ 2 ≤ 16 * ‖K (α_k X k)‖ ^ 2 := by
    obtain ⟨hkG, hknear⟩ := mem_filter.mp hk
    have hblock := negativeBlock_norm_lower length ((d : ℝ) * α_k X k) (by
      by_cases h : length = 1
      · exact Or.inl h
      · exact Or.inr ((mul_le_mul_of_nonneg_left hknear hl.le).trans (hcap (by omega))))
    have hmul := mul_le_mul hblock (hcomp k hkG) (norm_nonneg _) (norm_nonneg _)
    have hscaled : (length : ℝ) * ‖Z (α_k X k)‖ ≤ 4 * ‖K (α_k X k)‖ := by
      dsimp only [K]
      rw [norm_mul]
      nlinarith only [hmul]
    have hsquared := pow_le_pow_left₀ (by positivity) hscaled 2
    simpa only [mul_pow, show (4 : ℝ) ^ (2 : ℕ) = 16 by norm_num] using hsquared
  have hsum : (length : ℝ) ^ 2 * gridMean (P X) E Z ≤ 16 * (C * x X * length * L X ^ 4) := calc
    _ = (∑ k ∈ E, (length : ℝ) ^ 2 * ‖Z (α_k X k)‖ ^ 2) / (P X : ℝ) := by
      simp only [gridMean, α_k, ← mul_sum, mul_div_assoc]
    _ ≤ (∑ k ∈ E, 16 * ‖K (α_k X k)‖ ^ 2) / (P X : ℝ) :=
      div_le_div_of_nonneg_right (sum_le_sum hpoint) (Nat.cast_nonneg _)
    _ = 16 * gridMean (P X) E K := by simp only [gridMean, α_k, ← mul_sum, mul_div_assoc]
    _ ≤ 16 * gridMean (P X) (grid (P X)) K := by gcongr; exact Rows.gridMean_mono (P X) hgrid K
    _ ≤ _ := by gcongr; exact hstep X d length hX hd hlen hspan
  have hcancel : (length : ℝ) * gridMean (P X) E Z ≤ 16 * C * x X * L X ^ 4 := by
    apply le_of_mul_le_mul_left _ hl
    nlinarith only [hsum]
  change gridMean (P X) E Z ≤ 256 * C * x X * L X ^ 4 * z
  calc
    _ ≤ gridMean (P X) E Z * (16 * z * length) :=
      le_mul_of_one_le_right (Rows.gridMean_nonneg (P X) E Z) hinv
    _ = ((length : ℝ) * gridMean (P X) E Z) * (16 * z) := by ring
    _ ≤ (16 * C * x X * L X ^ 4) * (16 * z) := mul_le_mul_of_nonneg_right hcancel (by positivity)
    _ = _ := by ring

end
end Goldbach

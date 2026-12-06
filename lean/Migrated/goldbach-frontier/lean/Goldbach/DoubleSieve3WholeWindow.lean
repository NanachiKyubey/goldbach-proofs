import Goldbach.DoubleSieve3Defs
import Goldbach.SieveRangeClosingAuxWindow

/-! # Double sieve 3 · A2w: the step-window mass of the overshoot weight (Lemma W3)

`ds3_R_window` from `ds3_step_window`. The restricted step variance `C x L^K (length + length² / z)` at the
length `rankWindowLength X d w` gives the step-window mass `256 C x L^K (max w (d/x) + x^{-1/8})`: on the
witness set the negative block has modulus `≥ length/2` (`negativeBlock_norm_lower`),
`1/length ≤ 16 max w (d/x)` (`rankWindowLength_bounds`) and `1/z ≤ x^{-1/8}` since `z = ⌈x^{17/131}⌉` and
`17/131 ≥ 1/8`. This is `DoubleSieveWholeWindow` with `dsTheta → ds3Theta`, `dsStepR → ds3StepR`.

`window_mass_at` is the statement for one `X`, one table and one step: it uses the variance bound only at the
single length `rankWindowLength X d w`. -/

namespace Goldbach

open Finset PowerSavingRankRange SieveRangeClosing
open scoped Classical

noncomputable section

namespace DoubleSieve3Whole

/-- `1/⌈x^{17/131}⌉ ≤ x^{-1/8}`. -/
lemma inv_rough_le {X : ℕ} (hX : 3 ≤ X) :
    0 < (sr2Z X ds3Theta : ℝ) ∧ 1 / (sr2Z X ds3Theta : ℝ) ≤ x X ^ (-(1 / 8 : ℝ)) := by
  have hx := x_pos hX
  have hx1 : 1 ≤ x X := one_le_x hX
  have hZge : x X ^ (1 / 8 : ℝ) ≤ (sr2Z X ds3Theta : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [ds3Theta])).trans (Nat.le_ceil _)
  have hx8 : 0 < x X ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hx _
  refine ⟨hx8.trans_le hZge, ?_⟩
  rw [Real.rpow_neg hx.le, ← one_div]
  exact one_div_le_one_div_of_le hx8 hZge

/-- Lemma W3 for one `X`, one step `d` and one width `w`: the variance bound at the length
`rankWindowLength X d w` gives the mass bound on the witness set. -/
lemma window_mass_at {τ : DSTable} {X d : ℕ} {C : ℝ} {K : ℕ} (hC : 0 < C) (hX : 3 ≤ X)
    (hd : 1 ≤ d) (hdX : d ≤ X) {w : ℝ} {G : Finset ℕ} {Z : ℝ → ℂ} (hG : G ⊆ grid (P X))
    (hcomp : ∀ k ∈ G, ‖Z (α_k X k)‖ ≤ 2 * ‖ds3StepR τ X d (α_k X k)‖)
    (hstep : gridMean (P X) (grid (P X))
        (fun α => ds3StepR τ X d α * negativeBlock (rankWindowLength X d w) ((d : ℝ) * α)) ≤
      C * x X * L X ^ K * ((rankWindowLength X d w : ℕ) +
        ((rankWindowLength X d w : ℕ) : ℝ) ^ 2 / (sr2Z X ds3Theta : ℝ))) :
    gridMean (P X) (srWitness X G d w) Z ≤
      256 * C * x X * L X ^ K * (max w ((d : ℝ) / x X) + x X ^ (-(1 / 8 : ℝ))) := by
  let E := srWitness X G d w
  let length := rankWindowLength X d w
  let z := max w ((d : ℝ) / x X)
  let Kf (α : ℝ) := ds3StepR τ X d α * negativeBlock length ((d : ℝ) * α)
  obtain ⟨hlen, -, hinv, hcap⟩ := rankWindowLength_bounds (by omega) hd hdX w
  have hl : 0 < (length : ℝ) := Nat.cast_pos.mpr hlen
  have hx := x_pos hX
  have hL := L_pos X
  have hz : 0 < z := (div_pos (Nat.cast_pos.mpr hd) hx).trans_le (le_max_right _ _)
  have hgrid : E ⊆ grid (P X) := (filter_subset _ _).trans hG
  have hpoint (k : ℕ) (hk : k ∈ E) :
      (length : ℝ) ^ 2 * ‖Z (α_k X k)‖ ^ 2 ≤ 16 * ‖Kf (α_k X k)‖ ^ 2 := by
    obtain ⟨hkG, hknear⟩ := mem_filter.mp hk
    have hblock := negativeBlock_norm_lower length ((d : ℝ) * α_k X k) (by
      by_cases h : length = 1
      · exact Or.inl h
      · exact Or.inr ((mul_le_mul_of_nonneg_left hknear hl.le).trans (hcap (by omega))))
    have hc : ‖Z (α_k X k)‖ ≤ 2 * ‖ds3StepR τ X d (α_k X k)‖ := hcomp k hkG
    have hmul := mul_le_mul hblock hc (norm_nonneg _) (norm_nonneg _)
    have hscaled : (length : ℝ) * ‖Z (α_k X k)‖ ≤ 4 * ‖Kf (α_k X k)‖ := by
      dsimp only [Kf]
      rw [norm_mul]
      nlinarith only [hmul]
    have hsquared := pow_le_pow_left₀ (by positivity) hscaled 2
    simpa only [mul_pow, show (4 : ℝ) ^ (2 : ℕ) = 16 by norm_num] using hsquared
  obtain ⟨hZr, hroot⟩ := inv_rough_le hX
  have hB : 0 ≤ C * x X * L X ^ K := mul_nonneg (mul_nonneg hC.le hx.le) (pow_nonneg hL.le K)
  have hsum : (length : ℝ) ^ 2 * gridMean (P X) E Z ≤
      16 * (C * x X * L X ^ K * (length + (length : ℝ) ^ 2 / (sr2Z X ds3Theta : ℝ))) := calc
    _ = (∑ k ∈ E, (length : ℝ) ^ 2 * ‖Z (α_k X k)‖ ^ 2) / (P X : ℝ) := by
      simp only [gridMean, α_k, ← mul_sum, mul_div_assoc]
    _ ≤ (∑ k ∈ E, 16 * ‖Kf (α_k X k)‖ ^ 2) / (P X : ℝ) :=
      div_le_div_of_nonneg_right (sum_le_sum hpoint) (Nat.cast_nonneg _)
    _ = 16 * gridMean (P X) E Kf := by simp only [gridMean, α_k, ← mul_sum, mul_div_assoc]
    _ ≤ 16 * gridMean (P X) (grid (P X)) Kf := by
      gcongr; exact Rows.gridMean_mono (P X) hgrid Kf
    _ ≤ _ := by gcongr
  have hmain : gridMean (P X) E Z ≤
      16 * (C * x X * L X ^ K) * (1 / (length : ℝ) + 1 / (sr2Z X ds3Theta : ℝ)) := by
    apply le_of_mul_le_mul_left _ (pow_pos hl 2)
    refine hsum.trans_eq ?_
    field_simp
  have h1 : 1 / (length : ℝ) ≤ 16 * z := by
    rw [div_le_iff₀ hl]
    exact hinv
  have hr0 : 0 ≤ x X ^ (-(1 / 8 : ℝ)) := Real.rpow_nonneg hx.le _
  change gridMean (P X) E Z ≤ 256 * C * x X * L X ^ K * (z + x X ^ (-(1 / 8 : ℝ)))
  calc
    _ ≤ 16 * (C * x X * L X ^ K) * (1 / (length : ℝ) + 1 / (sr2Z X ds3Theta : ℝ)) := hmain
    _ ≤ 16 * (C * x X * L X ^ K) * (16 * z + x X ^ (-(1 / 8 : ℝ))) :=
      mul_le_mul_of_nonneg_left (add_le_add h1 hroot) (mul_nonneg (by norm_num) hB)
    _ ≤ 16 * (C * x X * L X ^ K) * (16 * (z + x X ^ (-(1 / 8 : ℝ)))) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by norm_num) hB)
    _ = _ := by ring

end DoubleSieve3Whole

open DoubleSieve3Whole

/-- Lemma W3: the step-window mass of the overshoot weight, constant `256·C`, the same `K`. -/
theorem ds3_R_window_of (hV : ds3_step_window) : ds3_R_window := by
  intro H τ hτ
  obtain ⟨C, K, hC, hstep⟩ := hV H
  refine ⟨256 * C, K, by positivity, ?_⟩
  intro X d hX hd hdX w G Z _ _ hG hcomp
  obtain ⟨hlen, hspan, -, -⟩ := rankWindowLength_bounds (show 0 < X by omega) hd hdX w
  exact window_mass_at hC hX hd hdX hG hcomp
    (hstep τ hτ X d (rankWindowLength X d w) hX hd hlen hspan)

end

end Goldbach

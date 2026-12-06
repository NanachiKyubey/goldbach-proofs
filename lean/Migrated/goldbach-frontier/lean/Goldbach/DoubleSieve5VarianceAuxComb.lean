import Goldbach.DoubleSieve5Defs
import Goldbach.DoubleSieve3WholeWindow
import Goldbach.DoubleSieveBox

/-! The restricted Fourier step estimate gives the required comb window on every subgrid. -/

namespace Goldbach.DS5Variance

open Finset PowerSavingRankRange SieveRangeClosing
open scoped Classical

noncomputable section

/-- Lemma W3 for one `X`, one step `d` and one width `w`: the variance bound at the length
`rankWindowLength X d w` gives the mass bound on the witness set. -/
theorem window_mass_at {St : DSStep} {X d : ℕ} {C t : ℝ} (ht : 1 / 8 ≤ t) {K : ℕ} (hC : 0 < C) (hX : 3 ≤ X)
    (hd : 1 ≤ d) (hdX : d ≤ X) {w : ℝ} {G : Finset ℕ} {Z : ℝ → ℂ} (hG : G ⊆ grid (P X))
    (hcomp : ∀ k ∈ G, ‖Z (α_k X k)‖ ≤ 2 * ‖St X d (α_k X k)‖)
    (hstep : gridMean (P X) (grid (P X))
        (fun α => St X d α * negativeBlock (rankWindowLength X d w) ((d : ℝ) * α)) ≤
      C * x X * L X ^ K * ((rankWindowLength X d w : ℕ) +
        ((rankWindowLength X d w : ℕ) : ℝ) ^ 2 / (x X ^ t))) :
    gridMean (P X) (srWitness X G d w) Z ≤
      256 * C * x X * L X ^ K * (max w ((d : ℝ) / x X) + x X ^ (-(1 / 8 : ℝ))) := by
  let E := srWitness X G d w
  let length := rankWindowLength X d w
  let z := max w ((d : ℝ) / x X)
  let Kf (α : ℝ) := St X d α * negativeBlock length ((d : ℝ) * α)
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
    have hc : ‖Z (α_k X k)‖ ≤ 2 * ‖St X d (α_k X k)‖ := hcomp k hkG
    have hmul := mul_le_mul hblock hc (norm_nonneg _) (norm_nonneg _)
    have hscaled : (length : ℝ) * ‖Z (α_k X k)‖ ≤ 4 * ‖Kf (α_k X k)‖ := by
      dsimp only [Kf]
      rw [norm_mul]
      nlinarith only [hmul]
    have hsquared := pow_le_pow_left₀ (by positivity) hscaled 2
    simpa only [mul_pow, show (4 : ℝ) ^ (2 : ℕ) = 16 by norm_num] using hsquared
  have hZr : 0 < x X ^ t := Real.rpow_pos_of_pos hx _
  have hroot : 1 / (x X ^ t) ≤ x X ^ (-(1 / 8 : ℝ)) := by
    rw [Real.rpow_neg hx.le, ← one_div]
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hx _)
      (Real.rpow_le_rpow_of_exponent_le (one_le_x hX) ht)
  have hB : 0 ≤ C * x X * L X ^ K := mul_nonneg (mul_nonneg hC.le hx.le) (pow_nonneg hL.le K)
  have hsum : (length : ℝ) ^ 2 * gridMean (P X) E Z ≤
      16 * (C * x X * L X ^ K * (length + (length : ℝ) ^ 2 / (x X ^ t))) := calc
    _ = (∑ k ∈ E, (length : ℝ) ^ 2 * ‖Z (α_k X k)‖ ^ 2) / (P X : ℝ) := by
      simp only [gridMean, α_k, ← mul_sum, mul_div_assoc]
    _ ≤ (∑ k ∈ E, 16 * ‖Kf (α_k X k)‖ ^ 2) / (P X : ℝ) :=
      div_le_div_of_nonneg_right (sum_le_sum hpoint) (Nat.cast_nonneg _)
    _ = 16 * gridMean (P X) E Kf := by simp only [gridMean, α_k, ← mul_sum, mul_div_assoc]
    _ ≤ 16 * gridMean (P X) (grid (P X)) Kf := by
      gcongr; exact Rows.gridMean_mono (P X) hgrid Kf
    _ ≤ _ := by gcongr
  have hmain : gridMean (P X) E Z ≤
      16 * (C * x X * L X ^ K) * (1 / (length : ℝ) + 1 / (x X ^ t)) := by
    apply le_of_mul_le_mul_left _ (pow_pos hl 2)
    refine hsum.trans_eq ?_
    field_simp
  have h1 : 1 / (length : ℝ) ≤ 16 * z := by
    rw [div_le_iff₀ hl]
    exact hinv
  have hr0 : 0 ≤ x X ^ (-(1 / 8 : ℝ)) := Real.rpow_nonneg hx.le _
  change gridMean (P X) E Z ≤ 256 * C * x X * L X ^ K * (z + x X ^ (-(1 / 8 : ℝ)))
  calc
    _ ≤ 16 * (C * x X * L X ^ K) * (1 / (length : ℝ) + 1 / (x X ^ t)) := hmain
    _ ≤ 16 * (C * x X * L X ^ K) * (16 * z + x X ^ (-(1 / 8 : ℝ))) :=
      mul_le_mul_of_nonneg_left (add_le_add h1 hroot) (mul_nonneg (by norm_num) hB)
    _ ≤ 16 * (C * x X * L X ^ K) * (16 * (z + x X ^ (-(1 / 8 : ℝ)))) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by norm_num) hB)
    _ = _ := by ring


/-- The restricted step variance for all sufficiently large scales at a fixed roughness exponent. -/
def StepVariance (St : DSStep) (t : ℝ) : Prop :=
  ∃ (C : ℝ) (K : ℕ), 0 < C ∧ sr2Eventually fun X =>
    ∀ d H : ℕ, 1 ≤ d → 1 ≤ H → d * H ≤ X →
      gridMean (P X) (grid (P X)) (fun α => St X d α * negativeBlock H ((d : ℝ) * α)) ≤
        C * x X * L X ^ K * (H + (H : ℝ) ^ 2 / (x X ^ t))

private theorem step_variance_all {St : DSStep} {t : ℝ} (hV : StepVariance St t) :
    ∃ (C : ℝ) (K : ℕ), 0 < C ∧ ∀ X d H : ℕ, 3 ≤ X → 1 ≤ d → 1 ≤ H → d * H ≤ X →
      gridMean (P X) (grid (P X)) (fun α => St X d α * negativeBlock H ((d : ℝ) * α)) ≤
        C * x X * L X ^ K * (H + (H : ℝ) ^ 2 / (x X ^ t)) := by
  obtain ⟨C, K, hC, X₀, _, hstep⟩ := hV
  let G (X d H : ℕ) := gridMean (P X) (grid (P X)) (fun α => St X d α * negativeBlock H ((d : ℝ) * α))
  have hG (X d H : ℕ) : 0 ≤ G X d H := by unfold G gridMean; positivity
  let S := ∑ X ∈ range X₀, ∑ d ∈ range X₀, ∑ H ∈ range X₀, G X d H
  have hS : 0 ≤ S := sum_nonneg fun X _ => sum_nonneg fun d _ => sum_nonneg fun H _ => hG X d H
  refine ⟨C + S, K, add_pos_of_pos_of_nonneg hC hS, ?_⟩
  intro X d H hX hd hH hspan
  have hx := x_pos hX
  have hx1 := one_le_x hX
  have hL := DSBox.one_le_L X (by omega)
  have hR : 1 ≤ x X * L X ^ K * (H + (H : ℝ) ^ 2 / (x X ^ t)) := by
    have hH' : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    have hZ := Real.rpow_pos_of_pos hx t
    have hsum : (1 : ℝ) ≤ (H : ℝ) + (H : ℝ) ^ 2 / (x X ^ t) :=
      hH'.trans (le_add_of_nonneg_right (by positivity))
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hx1 (one_le_pow₀ hL)) hsum
  by_cases h : X₀ ≤ X
  · have hb := hstep X h d H hd hH hspan
    calc _ ≤ C * x X * L X ^ K * (H + (H : ℝ) ^ 2 / (x X ^ t)) := hb
      _ ≤ _ := by
        have hm := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (a := C) hS)
          (zero_le_one.trans hR)
        simpa only [mul_assoc] using hm
  · have hd' : d ≤ X := (Nat.le_mul_of_pos_right d hH).trans hspan
    have hH' : H ≤ X := (Nat.le_mul_of_pos_left H hd).trans hspan
    have hsmall : G X d H ≤ S := by
      have hX₀ : X ∈ range X₀ := mem_range.mpr (by omega)
      have hd₀ : d ∈ range X₀ := mem_range.mpr (by omega)
      have hH₀ : H ∈ range X₀ := mem_range.mpr (by omega)
      calc _ ≤ ∑ H ∈ range X₀, G X d H := single_le_sum (fun H _ => hG X d H) hH₀
        _ ≤ ∑ d ∈ range X₀, ∑ H ∈ range X₀, G X d H :=
          single_le_sum (fun d _ => sum_nonneg fun H _ => hG X d H) hd₀
        _ ≤ S := single_le_sum (fun X _ => sum_nonneg fun d _ => sum_nonneg fun H _ => hG X d H) hX₀
    calc _ ≤ S := hsmall
      _ ≤ C + S := le_add_of_nonneg_left hC.le
      _ ≤ _ := by
        simpa only [mul_assoc] using le_mul_of_one_le_right (add_nonneg hC.le hS) hR

/-- The whole-factor comb estimate follows at every step, including zero width. -/
theorem wholeWindow_of_stepVariance {St : DSStep} {t : ℝ} (ht : 1 / 8 ≤ t)
    (hV : StepVariance St t) : dsWholeWindow St := by
  obtain ⟨C, K, hC, hstep⟩ := step_variance_all hV
  refine ⟨256 * C, K, by positivity, ?_⟩
  intro X d hX hd hdX w G Z _ _ hG hcomp
  obtain ⟨hlen, hspan, _, _⟩ := rankWindowLength_bounds (show 0 < X by omega) hd hdX w
  exact window_mass_at ht hC hX hd hdX hG hcomp
    (hstep X d (rankWindowLength X d w) hX hd hlen hspan)

end

end Goldbach.DS5Variance

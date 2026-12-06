import Goldbach.SieveRangeClosingAuxCommon
import Goldbach.PowerSavingRowsAuxMean

/-! Weighted Schur estimates for the two families of rectangle modes. -/

namespace Goldbach

open Finset SieveRangeClosing
open scoped Classical

noncomputable section

private lemma grid_no_wrap {X M N : ℕ} (hX : 3 ≤ X) (hprod : M * N ≤ Y X) :
    D X + 4 * (M : ℤ) * (N : ℤ) < (P X : ℤ) := by
  have hMN : (M : ℤ) * (N : ℤ) ≤ 2 * (X : ℤ) := by
    unfold Y at hprod
    exact_mod_cast hprod
  have hX₁ : (1 : ℤ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  unfold D Y P
  push_cast
  nlinarith only [hMN, hX₁, mul_nonneg (Int.natCast_nonneg X) (sub_nonneg.mpr hX₁)]

private lemma gridMean_complex_sum_le {ι : Type*} (modulus : ℕ) (E : Finset ℕ) (I : Finset ι)
    (c : ι → ℂ) (Z : ι → ℝ → ℂ) (B : ℝ) (hZ : ∀ i ∈ I, gridMean modulus E (Z i) ≤ B) :
    gridMean modulus E (fun α => ∑ i ∈ I, c i * Z i α) ≤ (∑ i ∈ I, ‖c i‖) ^ 2 * B := by
  let phase (i : ι) : ℂ := c i / (‖c i‖ : ℂ)
  have hphase (i : ι) : ‖phase i‖ ≤ 1 := by
    dsimp only [phase]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg (c i))]
    by_cases hc : ‖c i‖ = 0
    · simp [hc]
    · simp [div_self hc]
  have hterms (i : ι) : (‖c i‖ : ℂ) * phase i = c i := by
    by_cases hc : c i = 0
    · simp [phase, hc]
    · have hn : (‖c i‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hc
      dsimp only [phase]
      rw [mul_comm, div_mul_cancel₀ _ hn]
  have hscaled (i : ι) (hi : i ∈ I) : gridMean modulus E (fun α => phase i * Z i α) ≤ B := by
    refine le_trans ?_ (hZ i hi)
    unfold gridMean
    refine div_le_div_of_nonneg_right (sum_le_sum fun k _ => ?_) (Nat.cast_nonneg _)
    rw [norm_mul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hphase i)) 2
  have hsum := Rows.gridMean_weighted_sum_le modulus E I (fun i => ‖c i‖)
    (fun i α => phase i * Z i α) B (fun i _ => norm_nonneg (c i)) hscaled
  simpa only [← mul_assoc, hterms] using hsum

/-- Each mode of a rectangle sees the same row, so the two mode sums only cost their weights. -/
theorem sr_bad_rectangle_of (hSizes : sr_rect_sizes) (hProduct : sr_product_modes)
    (hModes : sr_rect_modes) : sr_bad_rectangle := by
  intro p
  obtain ⟨Xs, hXs, hsizes⟩ := hSizes p
  obtain ⟨Xm, _, hmodes⟩ := hModes p
  obtain ⟨Xl, _, hlogs⟩ := ps_log_budget_of 8 (srEps p) 10 (eps_pos p)
  refine ⟨max Xs (max Xm Xl), hXs.trans (le_max_left _ _), ?_⟩
  intro X hX A hA b hb E hE hrow
  simp only [max_le_iff] at hX
  obtain ⟨hxs, hxm, hxl⟩ := hX
  have hX3 := hXs.trans hxs
  have hx := x_pos hX3
  have hP : 0 < (P X : ℝ) := by unfold P; positivity
  have hL := L_pos X
  have hη : 0 < srEta X := by unfold srEta; positivity
  have hv : 0 < srV X p := Real.rpow_pos_of_pos hx _
  have hm := target_card_pos hX3 hA
  have hAne : (Aℤ A).Nonempty := by
    apply card_pos.mp
    simpa only [Aℤ, card_map] using (Nat.cast_pos.mp hm)
  have hgrid : E ⊆ range (P X) := hE.trans (filter_subset _ _)
  have hspec : ∀ k ∈ E, srEta X * ((Aℤ A).card : ℝ) ≤ ‖gridFourier (Aℤ A) (P X) k‖ := by
    intro k hk
    simpa only [Aℤ, card_map, m] using (mem_filter.mp (hE hk)).2
  obtain ⟨hM, hN, hprod, _, _⟩ := (hsizes X hxs).2 b hb
  obtain ⟨cut, hcut⟩ := hProduct X b.2 hN
  obtain ⟨hexpand, hcoeff, houter, hinner⟩ := hmodes X hxm b hb cut hcut
  have hprod' : (b.1 : ℝ) * (b.2 : ℝ) ≤ 2 * x X := by
    unfold Y at hprod
    unfold x
    exact_mod_cast hprod
  let B : ℝ := x X ^ srEps p
  have hB : 0 ≤ B := Real.rpow_nonneg hx.le _
  let bound : ℝ := 8 * x X * B ^ 4 * srV X p / srEta X ^ 2
  have hbound : 0 ≤ bound := by positivity
  let Z (h j : ℕ) (α : ℝ) :=
    bilinSum ((srPiece X p b h cut).a j) ((srPiece X p b h cut).b j) b.1 b.2 α
  have hmode (h : ℕ) (hh : h ∈ range (srCmpMod X)) (j : ℕ) :
      gridMean (P X) E (Z h j) ≤ bound := by
    have hs := weighted_schur (Aℤ A) (D X) (P X) b.1 b.2
      (targets_support_nonneg hA) (grid_no_wrap hX3 hprod) hM hN E hgrid
      (srEta X) (srHeight X p A b.2) hη (by unfold srHeight; positivity) hAne hspec hrow
      ((srPiece X p b h cut).a j) ((srPiece X p b h cut).b j) B B
      (fun k => (hcoeff h hh j k).1) (fun k => (hcoeff h hh j k).2)
    calc
      _ ≤ (4 * (b.1 : ℝ) * B ^ 2 * B ^ 2 * (P X : ℝ) * srHeight X p A b.2 /
          (srEta X * m A) ^ 2) / (P X : ℝ) := by
        apply div_le_div_of_nonneg_right _ hP.le
        simpa only [Aℤ, card_map, m, Z, gridPoint] using hs
      _ = 4 * ((b.1 : ℝ) * (b.2 : ℝ)) * B ^ 4 * srV X p / srEta X ^ 2 := by
        rw [srHeight]
        field_simp [hP.ne', hη.ne', hm.ne']
      _ ≤ 4 * (2 * x X) * B ^ 4 * srV X p / srEta X ^ 2 := by gcongr
      _ = bound := by dsimp only [bound]; ring
  have hweight (j : ℕ) (hj : j ∈ range (U_N b.2)) : 0 ≤ modeWeight b.2 j := by
    have hj' : (j : ℝ) ≤ (U_N b.2 : ℝ) := Nat.cast_le.mpr (mem_range.mp hj).le
    unfold modeWeight
    exact div_nonneg (by norm_num) (add_nonneg zero_le_one
      (le_min (Nat.cast_nonneg j) (sub_nonneg.mpr hj')))
  have hpiece (h : ℕ) (hh : h ∈ range (srCmpMod X)) :
      gridMean (P X) E (srPiece X p b h cut).val ≤ B ^ 2 * bound := calc
    _ ≤ (∑ j ∈ range (U_N b.2), modeWeight b.2 j) ^ 2 * bound :=
      Rows.gridMean_weighted_sum_le (P X) E (range (U_N b.2)) _ (Z h) bound
        hweight (fun j _ => hmode h hh j)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hbound
      exact pow_le_pow_left₀ (sum_nonneg hweight) hinner 2
  have hscale : 8 / srEta X ^ 2 ≤ B := calc
    _ = 8 * L X ^ 10 := by
      rw [srEta]
      field_simp [hL.ne']
    _ ≤ _ := by simpa only [abs_of_nonneg (show (0 : ℝ) ≤ 8 by norm_num)] using hlogs X hxl
  have hrect : srRect X p b = fun α =>
      ∑ h ∈ range (srCmpMod X), srCmpCoeff X h * (srPiece X p b h cut).val α := funext hexpand
  calc
    _ ≤ (∑ h ∈ range (srCmpMod X), ‖srCmpCoeff X h‖) ^ 2 * (B ^ 2 * bound) := by
      rw [hrect]
      exact gridMean_complex_sum_le (P X) E _ _ _ _ hpiece
    _ ≤ B ^ 2 * (B ^ 2 * bound) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) houter 2)
        (by positivity)
    _ = (x X * B ^ 8 * srV X p) * (8 / srEta X ^ 2) := by dsimp only [bound]; ring
    _ ≤ (x X * B ^ 8 * srV X p) * B := mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = (x X ^ (1 : ℝ) * (x X ^ srEps p) ^ (9 : ℕ)) * srV X p := by
      rw [Real.rpow_one]
      dsimp only [B]
      ring
    _ = _ := by
      rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx]
      norm_num [mul_comm (srEps p)]

end
end Goldbach

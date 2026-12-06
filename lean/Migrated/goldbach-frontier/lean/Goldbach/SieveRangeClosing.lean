import Goldbach.SieveRangeClosingAuxMass
import Goldbach.SieveRangeClosingAuxWitness
import Goldbach.SieveRangeClosingAuxWindow
import Goldbach.PowerSavingThird

/-! The witness-window contradiction and the exceptional-set bound. -/

namespace Goldbach

open Finset SieveRangeClosing
open scoped Classical

noncomputable section

/-- The same step gives both the lower witness mass and the upper step-window bound. -/
theorem sr_no_subset_of (hNorms : sr_global_norms) (hShell : sr_usable_shell)
    (hDecomposition : sr_decomposition) (hSizes : sr_rect_sizes) (hProduct : sr_product_modes)
    (hModes : sr_rect_modes) (hTypeI : sr_typeI_mass) (hDivisors : sr_divisor_budget) : sr_no_subset := by
  intro H p
  obtain ⟨Xg, hXg, hgood⟩ := sr_good_mass_of hNorms hShell hDecomposition hSizes hProduct hModes hTypeI H p
  obtain ⟨Xt, _, hwitness⟩ := sr_witness_mass_of hDivisors hSizes p
  obtain ⟨Xs, _, hsizes⟩ := hSizes p
  obtain ⟨Xu, _, hshell⟩ := hShell H p
  obtain ⟨C, hC, hwindow⟩ := sr_window_mass_of H
  have hgapWidth : 0 < srR p - 2 * srLambda p := by unfold srLambda; linarith only [r_pos p]
  have hgapClose : 0 < srR p - 4 * srLambda p := by unfold srLambda; linarith only [r_pos p]
  obtain ⟨Xw, _, hwidthLarge⟩ := ps_log_budget_of 8 _ 0 hgapWidth
  obtain ⟨Xc, _, hcloseLarge⟩ := ps_log_budget_of (8 * C) _ 9 hgapClose
  refine ⟨max Xg (max Xt (max Xs (max Xu (max Xw Xc)))), hXg.trans (le_max_left _ _), ?_⟩
  intro X hX A hA
  simp only [max_le_iff] at hX
  obtain ⟨hxg, hxt, hxs, hxu, hxw, hxc⟩ := hX
  have hX3 := hXg.trans hxg
  have hx := x_pos hX3
  have hL := L_pos X
  obtain ⟨b, hb, hmass⟩ := hgood X hxg A hA
  let G := srGood X p A b
  let w := srWidth X p b.2
  have hG : G ⊆ srUsable X p A := filter_subset _ _
  have hmassPos : 0 < gridMean (P X) G (srF₀ X p) := (div_pos hx (pow_pos hL 5)).trans_le hmass
  obtain ⟨τ, _, hw⟩ := hwitness X hxt A hA b hb G Subset.rfl hmassPos
  let d := (tripleQuot τ).natAbs
  change 1 ≤ d ∧ d * b.2 ≤ X ∧ srV X p / (2 * srDiv X p) * gridMean (P X) G (srF₀ X p) ≤
    gridMean (P X) (srWitness X G d w) (srF₀ X p) at hw
  obtain ⟨hd, hspan, hmassW⟩ := hw
  obtain ⟨_, hN, _, hNlower, _⟩ := (hsizes X hxs).2 b hb
  change x X ^ srR p / 2 < (b.2 : ℝ) at hNlower
  have hNr : 0 < (b.2 : ℝ) := Nat.cast_pos.mpr hN
  have hdX : d ≤ X := (by simpa only [mul_one] using Nat.mul_le_mul_left d hN : d ≤ d * b.2).trans hspan
  have hpow : 0 < x X ^ (2 * srLambda p) := Real.rpow_pos_of_pos hx _
  have hΓ : srGamma X p = 2 * x X ^ (2 * srLambda p) := by
    rw [srGamma, srDiv, srV, mul_div_assoc, ← Real.rpow_sub hx]
    congr 2
    ring
  have hΓone : 1 ≤ srGamma X p := by
    rw [hΓ]
    have h := Real.one_le_rpow (one_le_x hX3) (show 0 ≤ 2 * srLambda p by linarith only [lambda_pos p])
    linarith only [h]
  have hwidthBudget : 8 * x X ^ (2 * srLambda p) ≤ x X ^ srR p := calc
    _ ≤ x X ^ (srR p - 2 * srLambda p) * x X ^ (2 * srLambda p) :=
      mul_le_mul_of_nonneg_right (by simpa using hwidthLarge X hxw) hpow.le
    _ = _ := by rw [← Real.rpow_add hx, sub_add_cancel]
  have hwpos : 0 < w := by
    change 0 < srGamma X p / (b.2 : ℝ)
    rw [hΓ]
    positivity
  have hwle : w ≤ 1 / 2 := (div_le_iff₀ hNr).mpr (by rw [hΓ]; linarith only [hNlower, hwidthBudget])
  have hstepWidth : (d : ℝ) / x X ≤ w := calc
    _ ≤ 1 / (b.2 : ℝ) := (div_le_div_iff₀ hx hNr).mpr (by
      rw [one_mul]
      unfold x
      exact_mod_cast hspan)
    _ ≤ w := div_le_div_of_nonneg_right hΓone hNr.le
  have hstep := hwindow X d hX3 hd hdX w G (srF₀ X p) hwpos.le hwle
    (hG.trans (usable_subset_grid X p A)) (fun k hk => (hshell X hxu A hA).2 k (hG hk) d hd hdX)
  rw [max_eq_left hstepWidth] at hstep
  have hlower : x X / (2 * x X ^ (2 * srLambda p) * L X ^ 5) ≤
      gridMean (P X) (srWitness X G d w) (srF₀ X p) := calc
    _ = srV X p / (2 * srDiv X p) * (x X / L X ^ 5) := by
      have hinv : srV X p / (2 * srDiv X p) = 1 / (2 * x X ^ (2 * srLambda p)) := by
        rw [← hΓ, srGamma, one_div_div]
      rw [hinv]
      ring
    _ ≤ srV X p / (2 * srDiv X p) * gridMean (P X) G (srF₀ X p) :=
      mul_le_mul_of_nonneg_left hmass (by unfold srV srDiv; positivity)
    _ ≤ _ := hmassW
  have hupper : gridMean (P X) (srWitness X G d w) (srF₀ X p) ≤
      2 * C * x X * L X ^ 4 * x X ^ (2 * srLambda p) / (b.2 : ℝ) := calc
    _ ≤ C * x X * L X ^ 4 * w := hstep
    _ = _ := by dsimp only [w, srWidth]; rw [hΓ]; ring
  have hNbound : (b.2 : ℝ) ≤ 4 * C * L X ^ 9 * x X ^ (4 * srLambda p) := by
    apply le_of_mul_le_mul_left _ hx
    calc
      x X * (b.2 : ℝ) ≤ (2 * C * x X * L X ^ 4 * x X ^ (2 * srLambda p)) *
          (2 * x X ^ (2 * srLambda p) * L X ^ 5) :=
        (div_le_div_iff₀ (by positivity) hNr).mp (hlower.trans hupper)
      _ = _ := by
        rw [show 4 * srLambda p = 2 * srLambda p + 2 * srLambda p by ring, Real.rpow_add hx]
        ring
  have hcloseBudget : 8 * C * L X ^ 9 ≤ x X ^ (srR p - 4 * srLambda p) := by
    simpa only [abs_of_nonneg (show 0 ≤ 8 * C by positivity)] using hcloseLarge X hxc
  have hcloseBound : 4 * C * L X ^ 9 * x X ^ (4 * srLambda p) ≤ x X ^ srR p / 2 := calc
    _ = (8 * C * L X ^ 9 * x X ^ (4 * srLambda p)) / 2 := by ring
    _ ≤ (x X ^ (srR p - 4 * srLambda p) * x X ^ (4 * srLambda p)) / 2 := by
      gcongr
    _ = _ := by rw [← Real.rpow_add hx, sub_add_cancel]
  exact (not_le_of_gt hNlower) (hNbound.trans hcloseBound)

/-- Given the sieve-range estimates, the dyadic exceptional set is `O(X^θ)` for every `θ > 1/4`. -/
theorem sr_target_of (hNorms : sr_global_norms) (hShell : sr_usable_shell)
    (hDecomposition : sr_decomposition) (hSizes : sr_rect_sizes) (hProduct : sr_product_modes)
    (hModes : sr_rect_modes) (hTypeI : sr_typeI_mass) (hDivisors : sr_divisor_budget) : sr_target := by
  intro H θ hθ
  by_cases hthird : 1 / 3 < θ
  · exact goldbach_exceptional_third H θ hthird
  let p : SRParams := ⟨(θ + 1 / 4) / 2, θ, by linarith only [hθ], by linarith only [hθ], le_of_not_gt hthird⟩
  obtain ⟨X₁, _, hno⟩ := sr_no_subset_of hNorms hShell hDecomposition hSizes hProduct hModes hTypeI hDivisors H p
  refine GeneralTargets.dyadic_bound_of_eventually (B := sumFailures) (C := 1) (X₁ := X₁)
    (fun _ => filter_subset _ _) (by linarith only [hθ]) zero_lt_one ?_
  intro X _ hX
  have hcard : (sumFailures X).card < ⌈x X ^ p.a⌉₊ := by
    by_contra! hge
    obtain ⟨A, hA, hcard⟩ := exists_subset_card_eq hge
    exact hno X hX A ⟨hA, hcard⟩
  simpa only [one_mul, p, x] using (Nat.lt_ceil.mp hcard).le

end
end Goldbach

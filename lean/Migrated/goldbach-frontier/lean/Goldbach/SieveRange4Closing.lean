import Goldbach.SieveRange4ClosingAuxMass

/-! The witness-window contradiction and the stage-4 exceptional-set bound (`θ > 1/7`).

The target is proved at the exponent `a = min θ (1/3)` of the physical parameters, so stage 3's
theorem (and its closure) is not imported. -/

namespace Goldbach

open Finset
open SieveRangeClosing (x_pos one_le_x L_pos r_pos lambda_pos usable_subset_grid)
open scoped Classical

noncomputable section

/-- The step selected by the fine triples also satisfies the uniform prime-side comparison. -/
theorem sr4_no_subset_of : sr4_no_subset := by
  intro hSizes hWitness W T R c hc hUsable hNorm hDecomp hModes hTypeI H p
  let p₀ := p.primeSide
  have hBad : sr4Bad R := sr4_bad_rectangle_of hSizes R hModes
  obtain ⟨Xg, hXg, hgood⟩ :=
    sr4_good_mass_of hSizes W T R c hc hUsable hNorm hDecomp hTypeI hBad H p
  obtain ⟨Xt, _, hwitness⟩ := hWitness p
  obtain ⟨Xs, _, hsizes⟩ := hSizes p
  obtain ⟨Xe, _, hstepAt⟩ := sr_step_envelope_of sr_divisor_budget_of sr_second_arc_of p₀
  obtain ⟨C, hC, hwindow⟩ := sr_window_mass_of H
  have hgapWidth : 0 < srR p₀ - 2 * srLambda p₀ := by unfold srLambda; linarith only [r_pos p₀]
  have hgapClose : 0 < srR p₀ - 4 * srLambda p₀ := by unfold srLambda; linarith only [r_pos p₀]
  obtain ⟨Xw, _, hwidthLarge⟩ := ps_log_budget_of 8 _ 0 hgapWidth
  obtain ⟨Xc, _, hcloseLarge⟩ := ps_log_budget_of (8 * C) _ 9 hgapClose
  refine ⟨max Xg (max Xt (max Xs (max Xe (max Xw Xc)))), hXg.trans (le_max_left _ _), ?_⟩
  intro X hX A hA
  simp only [max_le_iff] at hX
  obtain ⟨hxg, hxt, hxs, hxe, hxw, hxc⟩ := hX
  have hX3 := hXg.trans hxg
  have hx := x_pos hX3
  have hL := L_pos X
  obtain ⟨b, hb, hmass⟩ := hgood X hxg A hA
  let G := srGood X p₀ A b
  let w := srWidth X p₀ b.2
  have hG : G ⊆ srUsable X p₀ A := filter_subset _ _
  have hmassPos : 0 < gridMean (P X) G (srF₀ X p₀) := (div_pos hx (pow_pos hL 5)).trans_le hmass
  obtain ⟨τ, _, hw⟩ := hwitness X hxt A hA b hb G Subset.rfl hmassPos
  let d := (tripleQuot τ).natAbs
  change 1 ≤ d ∧ d * b.2 ≤ X ∧ srV X p₀ / (2 * srDiv X p₀) * gridMean (P X) G (srF₀ X p₀) ≤
    gridMean (P X) (srWitness X G d w) (srF₀ X p₀) at hw
  obtain ⟨hd, hspan, hmassW⟩ := hw
  obtain ⟨_, hN, _, hNlower, _⟩ := (hsizes X hxs).2 b hb
  change x X ^ srR p₀ / 2 < (b.2 : ℝ) at hNlower
  have hNr : 0 < (b.2 : ℝ) := Nat.cast_pos.mpr hN
  have hdX : d ≤ X := (by simpa only [mul_one] using Nat.mul_le_mul_left d hN : d ≤ d * b.2).trans hspan
  have hpow : 0 < x X ^ (2 * srLambda p₀) := Real.rpow_pos_of_pos hx _
  have hΓ : srGamma X p₀ = 2 * x X ^ (2 * srLambda p₀) := by
    rw [srGamma, srDiv, srV, mul_div_assoc, ← Real.rpow_sub hx]
    congr 2
    ring
  have hΓone : 1 ≤ srGamma X p₀ := by
    rw [hΓ]
    have h := Real.one_le_rpow (one_le_x hX3) (show 0 ≤ 2 * srLambda p₀ by linarith only [lambda_pos p₀])
    linarith only [h]
  have hwidthBudget : 8 * x X ^ (2 * srLambda p₀) ≤ x X ^ srR p₀ := calc
    _ ≤ x X ^ (srR p₀ - 2 * srLambda p₀) * x X ^ (2 * srLambda p₀) :=
      mul_le_mul_of_nonneg_right (by simpa using hwidthLarge X hxw) hpow.le
    _ = _ := by rw [← Real.rpow_add hx, sub_add_cancel]
  have hwpos : 0 < w := by
    change 0 < srGamma X p₀ / (b.2 : ℝ)
    rw [hΓ]
    positivity
  have hwle : w ≤ 1 / 2 := (div_le_iff₀ hNr).mpr (by rw [hΓ]; linarith only [hNlower, hwidthBudget])
  have hstepWidth : (d : ℝ) / x X ≤ w := calc
    _ ≤ 1 / (b.2 : ℝ) := (div_le_div_iff₀ hx hNr).mpr (by
      rw [one_mul]
      unfold x
      exact_mod_cast hspan)
    _ ≤ w := div_le_div_of_nonneg_right hΓone hNr.le
  have hcomp (k : ℕ) (hk : k ∈ G) :
      ‖srF₀ X p₀ (α_k X k)‖ ≤ 2 * ‖stepError X d (α_k X k)‖ := by
    obtain ⟨hkUpper, hSize⟩ := mem_filter.mp (hG hk)
    obtain ⟨_, hkB⟩ := mem_filter.mp hkUpper
    have hStep := hstepAt X hxe k (usable_subset_grid X p₀ A (hG hk)) hkB d hd hdX
    have hTriangle := norm_add_le (srF₀ X p₀ (α_k X k) - stepError X d (α_k X k))
      (stepError X d (α_k X k))
    rw [sub_add_cancel] at hTriangle
    linarith only [hStep, hTriangle, hSize]
  have hstep := hwindow X d hX3 hd hdX w G (srF₀ X p₀) hwpos.le hwle
    (hG.trans (usable_subset_grid X p₀ A)) hcomp
  rw [max_eq_left hstepWidth] at hstep
  have hlower : x X / (2 * x X ^ (2 * srLambda p₀) * L X ^ 5) ≤
      gridMean (P X) (srWitness X G d w) (srF₀ X p₀) := calc
    _ = srV X p₀ / (2 * srDiv X p₀) * (x X / L X ^ 5) := by
      have hinv : srV X p₀ / (2 * srDiv X p₀) = 1 / (2 * x X ^ (2 * srLambda p₀)) := by
        rw [← hΓ, srGamma, one_div_div]
      rw [hinv]
      ring
    _ ≤ srV X p₀ / (2 * srDiv X p₀) * gridMean (P X) G (srF₀ X p₀) :=
      mul_le_mul_of_nonneg_left hmass (by unfold srV srDiv; positivity)
    _ ≤ _ := hmassW
  have hupper : gridMean (P X) (srWitness X G d w) (srF₀ X p₀) ≤
      2 * C * x X * L X ^ 4 * x X ^ (2 * srLambda p₀) / (b.2 : ℝ) := calc
    _ ≤ C * x X * L X ^ 4 * w := hstep
    _ = _ := by dsimp only [w, srWidth]; rw [hΓ]; ring
  have hNbound : (b.2 : ℝ) ≤ 4 * C * L X ^ 9 * x X ^ (4 * srLambda p₀) := by
    apply le_of_mul_le_mul_left _ hx
    calc
      x X * (b.2 : ℝ) ≤ (2 * C * x X * L X ^ 4 * x X ^ (2 * srLambda p₀)) *
          (2 * x X ^ (2 * srLambda p₀) * L X ^ 5) :=
        (div_le_div_iff₀ (by positivity) hNr).mp (hlower.trans hupper)
      _ = _ := by
        rw [show 4 * srLambda p₀ = 2 * srLambda p₀ + 2 * srLambda p₀ by ring, Real.rpow_add hx]
        ring
  have hcloseBudget : 8 * C * L X ^ 9 ≤ x X ^ (srR p₀ - 4 * srLambda p₀) := by
    simpa only [abs_of_nonneg (show 0 ≤ 8 * C by positivity)] using hcloseLarge X hxc
  have hcloseBound : 4 * C * L X ^ 9 * x X ^ (4 * srLambda p₀) ≤ x X ^ srR p₀ / 2 := calc
    _ = (8 * C * L X ^ 9 * x X ^ (4 * srLambda p₀)) / 2 := by ring
    _ ≤ (x X ^ (srR p₀ - 4 * srLambda p₀) * x X ^ (4 * srLambda p₀)) / 2 := by gcongr
    _ = _ := by rw [← Real.rpow_add hx, sub_add_cancel]
  exact (not_le_of_gt hNlower) (hNbound.trans hcloseBound)

/-- The divisor-weight exceptional-set bound for every exponent strictly above `1/7`.
The physical parameters use `a = min θ (1/3)`, and `x X ^ a ≤ X ^ θ` for `X ≥ 1`. -/
theorem sr4_target_of (hSigns : sr4_signs) (hMean : sr4_mean) (hClasses : sr4_classes)
    (hSizes : sr4_rect_sizes) (hDecomp : sr4_decomposition) (hModes : sr4_rect_modes)
    (hTypeI : sr4_typeI_mass) (hModel : sr4_model_coefficient) (hGap : sr4_failure_gap)
    (hNorm : sr4_weight_norm) (hTest : sr4_mixed_test) (hUsable : sr4_usable_mass) :
    sr4_target := by
  intro H θ hθ
  have hthird : sr4Theta < 1 / 3 := by norm_num [sr4Theta]
  let p : SRParams4 := ⟨min θ (1 / 3), lt_min hθ hthird, min_le_right _ _⟩
  let c : ℝ := 1 / 1250
  have hc : 0 < c := by norm_num [c]
  have hWnorm : sr4Norm sr4W := hNorm sr4W hSigns
  have hWgap : sr4Gap sr4W c := hGap sr4W c hc hSigns hMean (hModel sr4W hSigns hClasses)
  have hWusable : sr4Usable sr4W c := hUsable sr4W c hc hWnorm (hTest sr4W c hWgap)
  obtain ⟨X₁, _, hno⟩ := sr4_no_subset_of hSizes (sr4_witness_mass_of hSizes)
    sr4W sr4TypeI sr4Rect c hc hWusable hWnorm hDecomp hModes hTypeI H p
  have hθnonneg : 0 ≤ θ := (by norm_num [sr4Theta] : 0 ≤ sr4Theta).trans hθ.le
  refine GeneralTargets.dyadic_bound_of_eventually (B := sumFailures) (C := 1) (X₁ := X₁)
    (fun _ => filter_subset _ _) hθnonneg zero_lt_one ?_
  intro X hX3 hX
  have hcard : (sumFailures X).card < ⌈x X ^ p.a⌉₊ := by
    by_contra! hge
    obtain ⟨A, hA, hcard⟩ := exists_subset_card_eq hge
    exact hno X hX A ⟨hA, hcard⟩
  calc ((sumFailures X).card : ℝ) ≤ x X ^ p.a := (Nat.lt_ceil.mp hcard).le
    _ ≤ x X ^ θ := Real.rpow_le_rpow_of_exponent_le (one_le_x hX3) (min_le_left _ _)
    _ = 1 * (X : ℝ) ^ θ := by rw [one_mul]; rfl

end
end Goldbach

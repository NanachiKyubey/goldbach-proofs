import Goldbach.SemiprimeGoodMass
import Goldbach.SemiprimeWitness
import Goldbach.SieveRangeClosingAuxWindow

/-! The witness-window contradiction for the logarithmic spectral threshold. -/

namespace Goldbach.Semiprime

open Finset SieveRangeClosing
open scoped Classical

noncomputable section

/-- The same step gives both the lower witness mass and the upper step-window bound. -/
theorem no_subset (H : DirichletLZerosOnLine) (p : SemiprimeParams) :
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X ≥ X₁, ∀ A : Finset ℕ, ¬ spTargets X p A := by
  obtain ⟨Xg, hXg, hgood⟩ := good_mass H p
  obtain ⟨Xt, _, hwitness⟩ := witness_mass p
  obtain ⟨Xs, _, hZ⟩ := eventually_z_square p
  obtain ⟨Xu, _, hshell⟩ := usable_shell H p
  obtain ⟨C, hC, hwindow⟩ := sr_window_mass_of H
  have hgapWidth : 0 < p.γ - 2 * spLambda p := by linarith only [lambda_le_gamma p, lambda_pos p]
  have hgapClose : 0 < p.γ - 4 * spLambda p := by linarith only [lambda_le_gamma p, lambda_pos p]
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
  let G := spGood X p A b
  let w := spWidth X p b.2
  have hG : G ⊆ spUsable X p A := filter_subset _ _
  have hmassPos : 0 < gridMean (P X) G (spF₀ X p) := (div_pos hx (pow_pos hL 5)).trans_le hmass
  obtain ⟨τ, _, hw⟩ := hwitness X hxt A hA b hb G Subset.rfl hmassPos
  let d := (tripleQuot τ).natAbs
  change 1 ≤ d ∧ d * b.2 ≤ X ∧ spV X p / (2 * spDiv X p) * gridMean (P X) G (spF₀ X p) ≤
    gridMean (P X) (srWitness X G d w) (spF₀ X p) at hw
  obtain ⟨hd, hspan, hmassW⟩ := hw
  obtain ⟨_, hN, _, hzN, _⟩ := rectangle_lengths (hZ X hxs) hb
  have hNlower : x X ^ p.γ / 2 < (b.2 : ℝ) :=
    (div_le_div_of_nonneg_right (z_bounds (X := X) (by omega) p.γ_pos.le).1 (by norm_num)).trans_lt hzN
  have hNr : 0 < (b.2 : ℝ) := Nat.cast_pos.mpr hN
  have hdX : d ≤ X := (by simpa only [mul_one] using Nat.mul_le_mul_left d hN : d ≤ d * b.2).trans hspan
  have hpow : 0 < x X ^ (2 * spLambda p) := Real.rpow_pos_of_pos hx _
  have hΓ : spGamma X p = 2 * x X ^ (2 * spLambda p) := by
    rw [spGamma, spDiv, spV, mul_div_assoc, ← Real.rpow_sub hx]
    congr 2
    ring
  have hΓone : 1 ≤ spGamma X p := by
    rw [hΓ]
    have h := Real.one_le_rpow (one_le_x hX3) (show 0 ≤ 2 * spLambda p by linarith only [lambda_pos p])
    linarith only [h]
  have hwidthBudget : 8 * x X ^ (2 * spLambda p) ≤ x X ^ p.γ := calc
    _ ≤ x X ^ (p.γ - 2 * spLambda p) * x X ^ (2 * spLambda p) :=
      mul_le_mul_of_nonneg_right (by simpa using hwidthLarge X hxw) hpow.le
    _ = _ := by rw [← Real.rpow_add hx, sub_add_cancel]
  have hwpos : 0 < w := by
    change 0 < spGamma X p / (b.2 : ℝ)
    rw [hΓ]
    positivity
  have hwle : w ≤ 1 / 2 := (div_le_iff₀ hNr).mpr (by rw [hΓ]; linarith only [hNlower, hwidthBudget])
  have hstepWidth : (d : ℝ) / x X ≤ w := calc
    _ ≤ 1 / (b.2 : ℝ) := (div_le_div_iff₀ hx hNr).mpr (by
      rw [one_mul]
      unfold x
      exact_mod_cast hspan)
    _ ≤ w := div_le_div_of_nonneg_right hΓone hNr.le
  have hstep := hwindow X d hX3 hd hdX w G (spF₀ X p) hwpos.le hwle
    (hG.trans (usable_subset_grid X p A)) (fun k hk => (hshell X hxu A hA).2 k (hG hk) d hd hdX)
  rw [max_eq_left hstepWidth] at hstep
  have hlower : x X / (2 * x X ^ (2 * spLambda p) * L X ^ 5) ≤
      gridMean (P X) (srWitness X G d w) (spF₀ X p) := calc
    _ = spV X p / (2 * spDiv X p) * (x X / L X ^ 5) := by
      have hinv : spV X p / (2 * spDiv X p) = 1 / (2 * x X ^ (2 * spLambda p)) := by
        rw [← hΓ, spGamma, one_div_div]
      rw [hinv]
      ring
    _ ≤ spV X p / (2 * spDiv X p) * gridMean (P X) G (spF₀ X p) :=
      mul_le_mul_of_nonneg_left hmass (by unfold spV spDiv; positivity)
    _ ≤ _ := hmassW
  have hupper : gridMean (P X) (srWitness X G d w) (spF₀ X p) ≤
      2 * C * x X * L X ^ 4 * x X ^ (2 * spLambda p) / (b.2 : ℝ) := calc
    _ ≤ C * x X * L X ^ 4 * w := hstep
    _ = _ := by dsimp only [w, spWidth]; rw [hΓ]; ring
  have hNbound : (b.2 : ℝ) ≤ 4 * C * L X ^ 9 * x X ^ (4 * spLambda p) := by
    apply le_of_mul_le_mul_left _ hx
    calc
      x X * (b.2 : ℝ) ≤ (2 * C * x X * L X ^ 4 * x X ^ (2 * spLambda p)) *
          (2 * x X ^ (2 * spLambda p) * L X ^ 5) :=
        (div_le_div_iff₀ (by positivity) hNr).mp (hlower.trans hupper)
      _ = _ := by
        rw [show 4 * spLambda p = 2 * spLambda p + 2 * spLambda p by ring, Real.rpow_add hx]
        ring
  have hcloseBudget : 8 * C * L X ^ 9 ≤ x X ^ (p.γ - 4 * spLambda p) := by
    simpa only [abs_of_nonneg (show 0 ≤ 8 * C by positivity)] using hcloseLarge X hxc
  have hcloseBound : 4 * C * L X ^ 9 * x X ^ (4 * spLambda p) ≤ x X ^ p.γ / 2 := calc
    _ = (8 * C * L X ^ 9 * x X ^ (4 * spLambda p)) / 2 := by ring
    _ ≤ (x X ^ (p.γ - 4 * spLambda p) * x X ^ (4 * spLambda p)) / 2 := by
      gcongr
    _ = _ := by rw [← Real.rpow_add hx, sub_add_cancel]
  exact (not_le_of_gt hNlower) (hNbound.trans hcloseBound)

end

end Goldbach.Semiprime

import Goldbach.EnergySeventhMass
import Goldbach.EnergySeventhUsable
import Goldbach.EnergySeventhTypeI

/-!
# The witness-window contradiction for energy targets, and the energy bound at 1/7

`sr4_no_subset_of` for energy targets. The witness triple is a pair of `k`-tuples with a nonzero
quotient `h`, `d = |h|`, `d N ≤ kX`. Since `N > x^r / 2 ≥ k` this gives `d ≤ X`, and
`d / x ≤ k / N ≤ Γ / N` since `Γ = 2 x^(2λ) ≥ k`; so the step-window bound applies with the same
width as in stage 4 and the comparison of the two mass bounds is unchanged.

`energy_seventh_of_physical` is the energy bound from the three interfaces of the physical weight
(`sr4_signs`, `sr4_mean`, `sr4_classes`); this file does not import the stage-4 certificates.
-/

namespace Goldbach

open Finset
open SieveRangeClosing (x_pos one_le_x L_pos r_pos lambda_pos usable_subset_grid)
open scoped Classical

namespace EnergySeventh

open EnergyK

noncomputable section

/-- For large `X` there are no energy targets: every nonempty set `A` of Goldbach failures in
`[X, 2X]` has `|A|^(2k) < x^a E_k(A)`. -/
theorem no_targets7 (hSizes : sr4_rect_sizes) {W : SR4Weight} {T : SR4Type} {R : SR4Rectangle}
    {c : ℝ} (hc : 0 < c) (k : ℕ) (hk : 1 ≤ k) (hUsable : Usable7 W c k) (hNorm : sr4Norm W)
    (hDecomp : sr4Decomp W T R) (hModes : sr4Modes R) (hTypeI : TypeMass7 T k)
    (H : DirichletLZerosOnLine) (p : SRParams4) :
    sr2Eventually fun X => ∀ A : Finset ℕ, ¬ ETargets X p k A := by
  let p₀ := p.primeSide
  have hBad : Bad7 R k := bad_rectangle7 hSizes R hModes k
  obtain ⟨Xg, hXg, hgood⟩ := good_mass7 hSizes hc k hUsable hNorm hDecomp hTypeI hBad H p
  obtain ⟨Xt, _, hwitness⟩ := witness_mass7 hSizes p k hk
  obtain ⟨Xs, _, hsizes⟩ := hSizes p
  obtain ⟨Xe, _, hstepAt⟩ := sr_step_envelope_of sr_divisor_budget_of sr_second_arc_of p₀
  obtain ⟨C, hC, hwindow⟩ := sr_window_mass_of H
  have hgapWidth : 0 < srR p₀ - 2 * srLambda p₀ := by unfold srLambda; linarith only [r_pos p₀]
  have hgapClose : 0 < srR p₀ - 4 * srLambda p₀ := by unfold srLambda; linarith only [r_pos p₀]
  obtain ⟨Xw, _, hwidthLarge⟩ := ps_log_budget_of 8 _ 0 hgapWidth
  obtain ⟨Xc, _, hcloseLarge⟩ := ps_log_budget_of (8 * C) _ 9 hgapClose
  obtain ⟨Xk, _, hkLarge⟩ := ps_log_budget_of (2 * k) (srR p₀) 0 (r_pos p₀)
  obtain ⟨XΓ, _, hΓLarge⟩ := ps_log_budget_of k (2 * srLambda p₀) 0
    (by linarith only [lambda_pos p₀])
  refine ⟨max Xg (max Xt (max Xs (max Xe (max Xw (max Xc (max Xk XΓ)))))),
    hXg.trans (le_max_left _ _), ?_⟩
  intro X hX A hA
  simp only [max_le_iff] at hX
  obtain ⟨hxg, hxt, hxs, hxe, hxw, hxc, hxk, hxΓ⟩ := hX
  have hX3 := hXg.trans hxg
  have hx := x_pos hX3
  have hL := L_pos X
  obtain ⟨b, hb, hmass⟩ := hgood X hxg A hA
  let G := good7 X p₀ A k b
  let w := srWidth X p₀ b.2
  have hG : G ⊆ srUsable X p₀ A := filter_subset _ _
  have hmassPos : 0 < gridMean (P X) G (srF₀ X p₀) := (div_pos hx (pow_pos hL 5)).trans_le hmass
  obtain ⟨τ, _, hd, hspan, hmassW⟩ := hwitness X hxt A hA b hb G Subset.rfl hmassPos
  let d := (quotMap tupleSum τ).natAbs
  change 1 ≤ d at hd
  change d * b.2 ≤ k * X at hspan
  change srV X p₀ / (2 * srDiv X p₀) * gridMean (P X) G (srF₀ X p₀) ≤
    gridMean (P X) (srWitness X G d w) (srF₀ X p₀) at hmassW
  obtain ⟨_, hN, _, hNlower, _⟩ := (hsizes X hxs).2 b hb
  change x X ^ srR p₀ / 2 < (b.2 : ℝ) at hNlower
  have hNr : 0 < (b.2 : ℝ) := Nat.cast_pos.mpr hN
  have hkr : (2 * k : ℝ) ≤ x X ^ srR p₀ := by
    have h := hkLarge X hxk
    rwa [abs_of_nonneg (by positivity), pow_zero, mul_one] at h
  have hkN : k ≤ b.2 := by
    have h : (k : ℝ) ≤ (b.2 : ℝ) := by linarith only [hkr, hNlower]
    exact_mod_cast h
  have hdX : d ≤ X := by
    have hle : d * b.2 ≤ X * b.2 :=
      hspan.trans (by rw [mul_comm X]; exact Nat.mul_le_mul_right X hkN)
    exact Nat.le_of_mul_le_mul_right hle hN
  have hpow : 0 < x X ^ (2 * srLambda p₀) := Real.rpow_pos_of_pos hx _
  have hΓ : srGamma X p₀ = 2 * x X ^ (2 * srLambda p₀) := by
    rw [srGamma, srDiv, srV, mul_div_assoc, ← Real.rpow_sub hx]
    congr 2
    ring
  have hΓk : (k : ℝ) ≤ srGamma X p₀ := by
    have h := hΓLarge X hxΓ
    rw [abs_of_nonneg (Nat.cast_nonneg k), pow_zero, mul_one] at h
    rw [hΓ]
    linarith only [h, hpow]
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
    _ ≤ (k : ℝ) / (b.2 : ℝ) := (div_le_div_iff₀ hx hNr).mpr (by
      have hcast : ((d * b.2 : ℕ) : ℝ) ≤ ((k * X : ℕ) : ℝ) := Nat.cast_le.mpr hspan
      push_cast at hcast
      unfold x
      exact hcast)
    _ ≤ w := div_le_div_of_nonneg_right hΓk hNr.le
  have hcomp (j : ℕ) (hj : j ∈ G) :
      ‖srF₀ X p₀ (α_k X j)‖ ≤ 2 * ‖stepError X d (α_k X j)‖ := by
    obtain ⟨hjUpper, hSize⟩ := mem_filter.mp (hG hj)
    obtain ⟨_, hjB⟩ := mem_filter.mp hjUpper
    have hStep := hstepAt X hxe j (usable_subset_grid X p₀ A (hG hj)) hjB d hd hdX
    have hTriangle := norm_add_le (srF₀ X p₀ (α_k X j) - stepError X d (α_k X j))
      (stepError X d (α_k X j))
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

/-- No energy targets at the physical weight, from its three interfaces. -/
theorem no_targets_of_physical (hSigns : sr4_signs) (hMean : sr4_mean) (hClasses : sr4_classes)
    (H : DirichletLZerosOnLine) (p : SRParams4) (k : ℕ) (hk : 1 ≤ k) :
    sr2Eventually fun X => ∀ A : Finset ℕ, ¬ ETargets X p k A := by
  have hc : (0 : ℝ) < 1 / 1250 := by norm_num
  have hWnorm : sr4Norm sr4W := sr4_weight_norm_of sr4W hSigns
  have hWgap : sr4Gap sr4W (1 / 1250) :=
    sr4_failure_gap_of sr4W (1 / 1250) hc hSigns hMean
      (sr4_model_coefficient_of sr4W hSigns hClasses)
  exact no_targets7 sr4_rect_sizes_of hc k hk (usable_mass7 hc hWnorm hWgap k hk) hWnorm
    sr4_decomposition_of sr4_rect_modes_of (typeI_mass7 k hk) H p

/-- The hereditary `k`-fold energy bound at exponent `1/7`, from the three interfaces of the
physical weight. -/
theorem energy_seventh_of_physical (hSigns : sr4_signs) (hMean : sr4_mean)
    (hClasses : sr4_classes) (H : DirichletLZerosOnLine) (k : ℕ) (hk : 1 ≤ k) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X,
      (energy k A : ℝ) ≥ (A.card : ℝ) ^ (2 * k) * (X : ℝ) ^ (-(1 / 7 + ε)) := by
  have hθ : sr4Theta < min (1 / 7 + ε) (1 / 3) :=
    lt_min (by unfold sr4Theta; linarith) (by norm_num [sr4Theta])
  let p : SRParams4 := ⟨min (1 / 7 + ε) (1 / 3), hθ, min_le_right _ _⟩
  obtain ⟨X₁, hX₁, hnone⟩ := no_targets_of_physical hSigns hMean hClasses H p k hk
  refine ⟨X₁, fun X hX A hA => ?_⟩
  have hx1 : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr (by omega)
  have hx0 : (0 : ℝ) < X := by linarith
  rcases A.eq_empty_or_nonempty with hempty | hne
  · subst hempty
    have hzero : ((∅ : Finset ℕ).card : ℝ) ^ (2 * k) = 0 := by
      rw [card_empty, Nat.cast_zero]
      exact zero_pow (by omega)
    rw [hzero, zero_mul]
    exact Nat.cast_nonneg _
  · have hlt : m A ^ (2 * k) < x X ^ p.a * (energy k A : ℝ) := by
      by_contra hge
      exact hnone X hX A ⟨hA, hne, le_of_not_gt hge⟩
    have ha : p.a ≤ 1 / 7 + ε := min_le_left _ _
    have hxX : 0 < x X := hx0
    have hxa : 0 < x X ^ p.a := Real.rpow_pos_of_pos hxX _
    have h1 : m A ^ (2 * k) * x X ^ (-(p.a)) ≤ (energy k A : ℝ) := by
      rw [Real.rpow_neg hxX.le, ← div_eq_mul_inv, div_le_iff₀ hxa]
      linarith
    have h2 : (X : ℝ) ^ (-(1 / 7 + ε)) ≤ x X ^ (-(p.a)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    calc
      (A.card : ℝ) ^ (2 * k) * (X : ℝ) ^ (-(1 / 7 + ε)) ≤ m A ^ (2 * k) * x X ^ (-(p.a)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ _ := h1

end
end EnergySeventh
end Goldbach

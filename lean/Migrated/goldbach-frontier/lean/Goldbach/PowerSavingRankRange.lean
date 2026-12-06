import Goldbach.PowerSavingDefs
import Goldbach.PowerSavingRankRangeAuxVariance
import Goldbach.PowerSavingRankRangeAuxUnit
import Goldbach.PowerSavingRankRangeAuxWindow
import Goldbach.PowerSavingElementary
import Goldbach.PowerSavingGap
import Goldbach.PowerSavingShell
import Goldbach.PowerSavingTypeI
import Goldbach.PowerSavingBoxes
import Goldbach.PowerSavingRows
import Goldbach.PowerSavingProgressionsAuxMultiples

/-! Appendix A's rank-one closing, with saving exponent `0 < c < 1/6`. -/

namespace Goldbach

open Finset PowerSavingRankRange
open scoped Classical

noncomputable section

/-- Finite-grid mean square of a centered step sum times its negative-frequency window. -/
theorem ps_step_window_of : ps_step_window := by
  intro H
  obtain ⟨C, hC, hvariance⟩ := clipped_variance_bound H
  refine ⟨C, hC, ?_⟩
  intro X d length hX hd hlength hspan
  let : NeZero d := ⟨by omega⟩
  have hspan₁ : 1 ≤ d * length := Nat.mul_pos hd hlength
  have hdspan : d ≤ d * length := by simpa using Nat.mul_le_mul_left d hlength
  apply le_of_mul_le_mul_left _ (show 0 < (d : ℝ) from Nat.cast_pos.mpr hd)
  calc
    _ ≤ ∑ s ∈ range (d * length + Y X), ∑ z : ZMod d,
        ‖clippedClassError (Y X) (d * length) s z‖ ^ 2 := step_grid_le_clipped_variance hspan
    _ ≤ C * x X * (d * length : ℕ) * L X ^ 4 := hvariance X d _ hX hdspan hspan₁ hspan
    _ = _ := by push_cast; ring

/-- The unit-density sum is small on the shell, uniformly in the step. -/
theorem ps_unit_on_shell_of : ps_unit_on_shell := by
  intro p
  obtain ⟨Xa, hXa, harc⟩ := ps_second_arc_of p
  obtain ⟨Xd, _, hdiv⟩ := ps_divisor_budget_of p
  obtain ⟨Xl, _, hlog⟩ := ps_log_budget_of 18 (ξ p) 1 (PowerSavingShell.xi_pos p)
  refine ⟨max Xa (max Xd Xl), le_trans hXa (le_max_left _ _), ?_⟩
  intro X hX k d _ hshell hd hdX
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hB : 0 < B₀ X p := Real.rpow_pos_of_pos hx _
  have hL : 0 ≤ L X := by linarith only [PowerSavingGap.one_le_L X]
  obtain ⟨arc, ha, hlo, hhi, hβ⟩ := harc X (by omega) _ _ ((chosenArc X k).property (by omega)) hshell
  have hscale : Progression.rowScale d ≤ 3 * L X := by
    have hdx : (d : ℝ) ≤ x X := Nat.cast_le.mpr hdX
    have hd2x : (d : ℝ) ≤ 2 * x X := by linarith only [hdx, hx]
    exact (Progression.rowScale_le d hd).trans
      (mul_le_mul_of_nonneg_left (PowerSavingShell.one_add_log_le_L hd hd2x) (by norm_num))
  have hdivisors : (d.divisors.card : ℝ) ≤ x X ^ ξ p := (hdiv X (by omega) d hd (by omega)).1
  have hbudget : 18 * L X ≤ x X ^ ξ p := by simpa using hlog X (by omega)
  have hden : max (arc.q : ℝ) (2 * (Y X : ℝ) / arc.q) ≤ 6 * x X / B₀ X p := by
    apply max_le
    · exact hhi.trans (div_le_div_of_nonneg_right (by linarith only [hx]) hB.le)
    · calc
        _ ≤ 2 * (Y X : ℝ) / (3 * B₀ X p / 4) := div_le_div_of_nonneg_left (by positivity) (by positivity) hlo
        _ = (16 / 3) * x X / B₀ X p := by rw [PowerSavingGap.cast_Y]; ring
        _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [hx]) hB.le
  have hquot : x X / B₀ X p = x X ^ (1 - a p + p.s) := calc
    _ = x X ^ (1 : ℝ) / x X ^ (a p - p.s) := by rw [Real.rpow_one, B₀]
    _ = _ := by rw [← Real.rpow_sub hx]; congr 1; ring
  calc
    _ ≤ Progression.rowScale d * (d.divisors.card : ℝ) * max (arc.q : ℝ) (2 * (Y X : ℝ) / arc.q) :=
      unit_expSum_le ps_interval_geom_of hd (Y X) arc ha hβ
    _ ≤ (3 * L X * x X ^ ξ p) * (6 * x X / B₀ X p) := by gcongr
    _ = (18 * L X) * x X ^ ξ p * (x X / B₀ X p) := by ring
    _ ≤ x X ^ ξ p * x X ^ ξ p * (x X / B₀ X p) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbudget (by positivity)) (by positivity)
    _ = _ := by rw [hquot, ← Real.rpow_add hx, ← Real.rpow_add hx]; congr 1; ring

private theorem rank_shell_mass : ps_shell_mass :=
  ps_shell_mass_of ps_log_budget_of ps_model_weights_of (ps_signed_gap_of ps_log_budget_of)

private lemma target_card_lower {X : ℕ} {A : Finset ℕ} {p : PSExponents} (hA : Targets X A p) :
    x X ^ a p ≤ m A := by
  unfold m
  rw [hA.2]
  exact Nat.le_ceil _

private lemma shell_subset_grid (X : ℕ) (A : Finset ℕ) (p : PSExponents) : ℋ X A p ⊆ grid (P X) :=
  (filter_subset _ _).trans (filter_subset _ _)

private lemma highShell_subset_shell (X : ℕ) (A : Finset ℕ) (p : PSExponents) :
    highShell X A p ⊆ ℋ X A p := filter_subset _ _

private lemma low_shell_mass {X : ℕ} {A : Finset ℕ} {p : PSExponents} (hx : 0 < x X)
    (hA : Targets X A p) (hcard : ((Spec X A p).card : ℝ) / P X ≤ 1 / (η X p ^ 2 * m A))
    (hbudget : 32 ≤ x X ^ (2 * p.s - 2 * ξ p)) :
    gridMean (P X) ((ℋ X A p).filter fun k => ¬ 2 * V X p ≤ ‖F X (α_k X k)‖) (F X) ≤ x X / 8 := by
  let low := (ℋ X A p).filter fun k => ¬ 2 * V X p ≤ ‖F X (α_k X k)‖
  have hP : 0 < (P X : ℝ) := by unfold P; positivity
  have hA' := target_card_lower hA
  have hcount : (low.card : ℝ) / P X ≤ 1 / (η X p ^ 2 * x X ^ a p) := calc
    _ ≤ ((Spec X A p).card : ℝ) / P X := div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card ((filter_subset _ _).trans (filter_subset _ _)))) hP.le
    _ ≤ 1 / (η X p ^ 2 * m A) := hcard
    _ ≤ _ := one_div_le_one_div_of_le
      (mul_pos (sq_pos_of_pos (Real.rpow_pos_of_pos hx _)) (Real.rpow_pos_of_pos hx _))
      (mul_le_mul_of_nonneg_left hA' (sq_nonneg _))
  have hsum : (∑ k ∈ low, ‖F X (α_k X k)‖ ^ 2) ≤ (low.card : ℝ) * (2 * V X p) ^ 2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun k hk => ?_
    exact pow_le_pow_left₀ (norm_nonneg _) (le_of_lt (lt_of_not_ge (mem_filter.mp hk).2)) 2
  change gridMean (P X) low (F X) ≤ _
  calc
    _ ≤ (low.card : ℝ) * (2 * V X p) ^ 2 / P X := div_le_div_of_nonneg_right hsum hP.le
    _ = ((low.card : ℝ) / P X) * (2 * V X p) ^ 2 := by ring
    _ ≤ (1 / (η X p ^ 2 * x X ^ a p)) * (2 * V X p) ^ 2 := mul_le_mul_of_nonneg_right hcount (sq_nonneg _)
    _ = 4 * (x X ^ (dStar p * (2 : ℕ)) / x X ^ (-ξ p * (2 : ℕ) + a p)) := by
      rw [one_div_mul_eq_div, V, η, mul_pow, ← Real.rpow_mul_natCast hx.le,
        ← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx, mul_div_assoc]
      norm_num
    _ = 4 * x X ^ (1 - (2 * p.s - 2 * ξ p)) := by
      rw [← Real.rpow_sub hx, show dStar p * (2 : ℕ) - (-ξ p * (2 : ℕ) + a p) =
        1 - (2 * p.s - 2 * ξ p) by unfold dStar w; push_cast; ring]
    _ = 4 * x X / x X ^ (2 * p.s - 2 * ξ p) := by rw [Real.rpow_sub hx, Real.rpow_one, mul_div_assoc]
    _ ≤ 4 * x X / 32 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hbudget
    _ = _ := by ring

/-- A subshell of mass at least `x / 8` on which every centered step sum is large. -/
theorem ps_high_shell_of : ps_high_shell := by
  intro H p
  obtain ⟨Xs, hXs, hshell⟩ := rank_shell_mass H p
  obtain ⟨Xu, _, hunit⟩ := ps_unit_on_shell_of p
  have hmargin₁ : 0 < 2 * p.s - 2 * ξ p := by unfold ξ s; linarith only [p.s_pos]
  let exponent := 1 - a p + p.s + 2 * ξ p
  have hmargin₂ : 0 < dStar p - exponent := by
    have hm := p.margin
    unfold rangeGap at hm
    dsimp [exponent, dStar, w, a, c, ξ, s]
    linarith only [hm, p.s_pos]
  obtain ⟨Xl, _, hlow⟩ := ps_log_budget_of 32 _ 0 hmargin₁
  obtain ⟨Xg, _, hgap⟩ := ps_log_budget_of 2 _ 0 hmargin₂
  refine ⟨max Xs (max Xu (max Xl Xg)), le_trans hXs (le_max_left _ _), ?_⟩
  intro X hX A hA
  have hx₁ : 1 ≤ x X := Nat.one_le_cast.mpr (by omega)
  have hx := zero_lt_one.trans_le hx₁
  obtain ⟨hcard, hmass, hmodel⟩ := hshell X (by omega) A hA
  have hlowMass := low_shell_mass hx hA hcard (by simpa using hlow X (by omega))
  have hsplit := PowerSavingShell.gridMean_filter_add (P X) (ℋ X A p) (F X)
    (fun k => 2 * V X p ≤ ‖F X (α_k X k)‖)
  change gridMean (P X) (highShell X A p) (F X) + _ = _ at hsplit
  refine ⟨by linarith only [hmass, hlowMass, hsplit], ?_⟩
  intro k hk d hd hdX
  have hks := highShell_subset_shell X A p hk
  have hkgrid : k < P X := mem_range.mp (shell_subset_grid X A p hks)
  have hunitAt : ‖expSum (unitDensity d) (Y X) (α_k X k)‖ ≤ x X ^ exponent :=
    hunit X (by omega) k d hkgrid (mem_filter.mp hks).2 hd hdX
  have hmodelAt : ‖Sg X (α_k X k)‖ ≤ x X ^ exponent := (hmodel k hks).trans
    (Real.rpow_le_rpow_of_exponent_le hx₁ (by dsimp [exponent]; linarith only [PowerSavingShell.xi_pos p]))
  have htwo : 2 * x X ^ exponent ≤ V X p := calc
    _ ≤ x X ^ (dStar p - exponent) * x X ^ exponent :=
      mul_le_mul_of_nonneg_right (by simpa using hgap X (by omega)) (by positivity)
    _ = _ := by rw [← Real.rpow_add hx, sub_add_cancel, V]
  have hF : F X (α_k X k) =
      stepError X d (α_k X k) + expSum (unitDensity d) (Y X) (α_k X k) - Sg X (α_k X k) := by
    rw [Boxes.centered_eq]
    unfold stepError
    ring
  have hnorm : ‖F X (α_k X k)‖ ≤ ‖stepError X d (α_k X k)‖ + V X p := calc
    _ ≤ ‖stepError X d (α_k X k)‖ + ‖expSum (unitDensity d) (Y X) (α_k X k)‖ + ‖Sg X (α_k X k)‖ := by
      rw [hF]
      exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by linarith only [hunitAt, hmodelAt, htwo]
  have hlarge := (mem_filter.mp hk).2
  linarith only [hlarge, hnorm]

/-- Count high-shell frequencies in a discrete near-period window. -/
theorem ps_rank_occupancy_of : ps_rank_occupancy := by
  intro H p
  obtain ⟨C, hC, hstep⟩ := ps_step_window_of H
  obtain ⟨X₁, hX₁, hhigh⟩ := ps_high_shell_of H p
  refine ⟨64 * C, by positivity, X₁, hX₁, ?_⟩
  intro X hX A d t hA hd hdX _ _
  let E := (highShell X A p).filter (fun k => torusDist (((d : ℤ) : ℝ) * gridPoint (P X) k) ≤ t)
  let length := rankWindowLength X d t
  let z := max t ((d : ℝ) / x X)
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hP : 0 < (P X : ℝ) := by unfold P; positivity
  have hV : 0 < V X p := Real.rpow_pos_of_pos hx _
  have hz : 0 < z := (div_pos (Nat.cast_pos.mpr hd) hx).trans_le (le_max_right _ _)
  obtain ⟨hlen, hspan, hinv, hcap⟩ := rankWindowLength_bounds (by omega) hd hdX t
  have hl : 0 < (length : ℝ) := Nat.cast_pos.mpr hlen
  have hgrid : E ⊆ grid (P X) := (filter_subset _ _).trans
    ((highShell_subset_shell X A p).trans (shell_subset_grid X A p))
  let weight (k : ℕ) := ‖stepError X d (α_k X k) * negativeBlock length ((d : ℝ) * α_k X k)‖ ^ 2
  have hpoint (k : ℕ) (hk : k ∈ E) : (V X p * (length : ℝ) / 2) ^ 2 ≤ weight k := by
    obtain ⟨hkH, hknear⟩ := mem_filter.mp hk
    have ht : torusDist ((d : ℝ) * α_k X k) ≤ t := by simpa only [Int.cast_natCast, α_k] using hknear
    have hwindow := negativeBlock_norm_lower length ((d : ℝ) * α_k X k) (by
      by_cases h : length = 1
      · exact Or.inl h
      · exact Or.inr ((mul_le_mul_of_nonneg_left ht hl.le).trans (hcap (by omega))))
    have hlarge := (hhigh X hX A hA).2 k hkH d hd hdX
    apply pow_le_pow_left₀ (by positivity) _ 2
    rw [norm_mul, mul_div_assoc]
    exact mul_le_mul hlarge hwindow (by positivity) (norm_nonneg _)
  have hsum : (E.card : ℝ) * (V X p * (length : ℝ) / 2) ^ 2 ≤
      (C * x X * (length : ℝ) * L X ^ 4) * (P X : ℝ) := calc
    _ = ∑ _k ∈ E, (V X p * (length : ℝ) / 2) ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ E, weight k := sum_le_sum hpoint
    _ ≤ ∑ k ∈ grid (P X), weight k := sum_le_sum_of_subset_of_nonneg hgrid (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := (div_le_iff₀ hP).mp (hstep X d length (by omega) hd hlen hspan)
  have hcancel : (E.card : ℝ) * V X p ^ 2 * (length : ℝ) ≤ 4 * C * (P X : ℝ) * x X * L X ^ 4 := by
    apply le_of_mul_le_mul_right _ hl
    nlinarith only [hsum]
  change (E.card : ℝ) ≤ (64 * C) * (P X : ℝ) * x X * L X ^ 4 * z / V X p ^ 2
  apply (le_div_iff₀ (sq_pos_of_pos hV)).mpr
  calc
    _ ≤ ((E.card : ℝ) * V X p ^ 2) * (16 * z * (length : ℝ)) :=
      le_mul_of_one_le_right (by positivity) hinv
    _ = ((E.card : ℝ) * V X p ^ 2 * (length : ℝ)) * (16 * z) := by ring
    _ ≤ (4 * C * (P X : ℝ) * x X * L X ^ 4) * (16 * z) :=
      mul_le_mul_of_nonneg_right hcancel (by positivity)
    _ = _ := by ring

private lemma witnessCount_natAbs (modulus : ℕ) (Θ : Finset ℕ) (h : ℤ) (width : ℝ) :
    witnessCount modulus Θ (h.natAbs : ℤ) width = witnessCount modulus Θ h width := by
  rw [Int.natCast_natAbs]
  rcases le_or_gt 0 h with hh | hh
  · rw [abs_of_nonneg hh]
  · simp only [witnessCount, abs_of_neg hh, Int.cast_neg, neg_mul, torusDist_neg]

private lemma rank_scales {X : ℕ} (hx : 0 < x X) (p : PSExponents) :
    Λ X p = 2 * x X ^ (21 * ξ p) ∧ ω X p = x X ^ (-21 * ξ p) / 4 := by
  constructor
  · rw [Λ, Dv, v, mul_div_assoc, ← Real.rpow_sub hx]
    congr 2
    ring
  · rw [ω, Dv, v, div_mul_eq_div_div_swap, ← Real.rpow_sub hx]
    congr 2
    ring

private lemma rank_gap (p : PSExponents) : 0 < r p - 2 * δ p - 46 * ξ p := by
  have hm := p.margin
  unfold rangeGap at hm
  unfold r u a c δ ξ s
  linarith only [hm, p.s_pos]

private lemma rank_length_bound {X N : ℕ} (p : PSExponents) (hx : 0 < x X) (hN : 0 < (N : ℝ))
    {C count : ℝ} (hC : 0 < C) (hlog : L X ^ 4 ≤ x X ^ ξ p)
    (hlower : (P X : ℝ) * x X ^ (-1 / 2 - 24 * ξ p) / 64 ≤ count)
    (hupper : count ≤ C * (P X : ℝ) * x X * L X ^ 4 * fineWidth X N p / V X p ^ 2) :
    (N : ℝ) ≤ 128 * C * x X ^ (2 * δ p + 46 * ξ p) := by
  have hΛ := (rank_scales hx p).1
  have hV : V X p ^ 2 = x X ^ (3 / 2 - 2 * δ p) := by
    rw [V, ← Real.rpow_mul_natCast hx.le]
    congr 1
    unfold dStar w a c δ
    push_cast
    ring
  have hnum : x X * x X ^ ξ p * x X ^ (21 * ξ p) = x X ^ (1 + 22 * ξ p) := calc
    _ = x X ^ (1 : ℝ) * x X ^ ξ p * x X ^ (21 * ξ p) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hx, ← Real.rpow_add hx]; congr 1; ring
  have hratio : x X * x X ^ ξ p * x X ^ (21 * ξ p) / V X p ^ 2 =
      x X ^ (-1 / 2 + 2 * δ p + 22 * ξ p) := by
    rw [hV, hnum, ← Real.rpow_sub hx]
    congr 1
    ring
  have hb : count ≤ (2 * C) * (P X : ℝ) * x X ^ (-1 / 2 + 2 * δ p + 22 * ξ p) / (N : ℝ) := calc
    _ ≤ C * (P X : ℝ) * x X * L X ^ 4 * fineWidth X N p / V X p ^ 2 := hupper
    _ ≤ C * (P X : ℝ) * x X * x X ^ ξ p * (2 * x X ^ (21 * ξ p) / (N : ℝ)) / V X p ^ 2 := by
      rw [fineWidth, hΛ]
      gcongr
    _ = (2 * C) * (P X : ℝ) * (x X * x X ^ ξ p * x X ^ (21 * ξ p) / V X p ^ 2) / (N : ℝ) := by ring
    _ = _ := by rw [hratio]
  have hsplit : x X ^ (-1 / 2 + 2 * δ p + 22 * ξ p) =
      x X ^ (-1 / 2 - 24 * ξ p) * x X ^ (2 * δ p + 46 * ξ p) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  have hcompare := (le_div_iff₀ hN).mp (hlower.trans hb)
  rw [hsplit] at hcompare
  have hP : 0 < (P X : ℝ) := by unfold P; positivity
  apply le_of_mul_le_mul_right _ (show 0 < (P X : ℝ) * x X ^ (-1 / 2 - 24 * ξ p) / 64 by positivity)
  convert hcompare using 1 <;> ring

private theorem rank_no_targets (H : DirichletLZerosOnLine) (p : PSExponents) :
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X → ∀ A : Finset ℕ, ¬ Targets X A p := by
  have hPackage := ps_box_package_of ps_log_budget_of ps_divisor_budget_of ps_interval_geom_of
    ps_hb_boxes_of (ps_box_discard_of ps_log_budget_of ps_divisor_budget_of ps_interval_geom_of) rank_shell_mass
  have hGood := ps_good_piece_of hPackage (ps_arc_bounds_of ps_log_budget_of ps_model_weights_of)
  obtain ⟨Xh, hXh, hhigh⟩ := ps_high_shell_of H p
  obtain ⟨Xg, _, hgood⟩ := hGood H p
  obtain ⟨Xq, _, hcommon⟩ := ps_common_quotients_of ps_divisor_budget_of p
  obtain ⟨C, hC, Xo, _, hoccupancy⟩ := ps_rank_occupancy_of H p
  obtain ⟨Xl, _, hlog⟩ := ps_log_budget_of 1 (ξ p) 4 (PowerSavingShell.xi_pos p)
  have hδ : 0 < δ p := by unfold δ; linarith only [p.c_pos, p.s_pos]
  have hwidthMargin : 0 < r p - 21 * ξ p := by linarith only [rank_gap p, hδ, PowerSavingShell.xi_pos p]
  obtain ⟨Xw, _, hwidth⟩ := PowerSavingProgressions.eventually_rpow_gt 4 _ (by norm_num) hwidthMargin
  obtain ⟨Xp, _, hpower⟩ := PowerSavingProgressions.eventually_rpow_gt (128 * C) _ (by positivity) (rank_gap p)
  let X₁ := max Xh (max Xg (max Xq (max Xo (max Xl (max Xw Xp)))))
  refine ⟨X₁, hXh.trans (le_max_left _ _), ?_⟩
  intro X hX A hA
  dsimp only [X₁] at hX
  have hx₁ : 1 ≤ x X := Nat.one_le_cast.mpr (by omega)
  have hx := zero_lt_one.trans_le hx₁
  let E := highShell X A p
  have hEs := highShell_subset_shell X A p
  have hE := (hhigh X (by omega) A hA).1
  obtain ⟨T, hT, hcount⟩ := hgood X (by omega) A E hA hEs hE
  let Θ := 𝒢_T X A T E p
  have hΘE : Θ ⊆ E := filter_subset _ _
  have hΘ : Θ ⊆ grid (P X) := hΘE.trans (hEs.trans (shell_subset_grid X A p))
  have hR : 0 < (Θ.card : ℝ) := (show 0 < goodCountLower X p by unfold goodCountLower P; positivity).trans_le hcount
  have hΘne : Θ.Nonempty := card_pos.mp (Nat.cast_pos.mp hR)
  have hrow : ∀ k ∈ Θ, W_T X A T p ≤ pieceRow X A T k := fun _ hk => (mem_filter.mp hk).2
  obtain ⟨htriples, hquotient⟩ := hcommon X (by omega) A T Θ hA hT hΘne hΘ hrow
  have hm : 0 < m A := (Real.rpow_pos_of_pos hx _).trans_le (target_card_lower hA)
  have hv : 0 < v X p := Real.rpow_pos_of_pos hx _
  have htriplesne : (commonTriples X A T.N Θ p).Nonempty :=
    card_pos.mp (Nat.cast_pos.mp ((show 0 < v X p * (m A) ^ 2 / 4 by positivity).trans_le htriples))
  obtain ⟨triple, htriple⟩ := htriplesne
  let h := tripleQuot triple
  obtain ⟨hh, hhN, hwitness⟩ := hquotient h (mem_image_of_mem _ htriple)
  let d := h.natAbs
  let width := fineWidth X T.N p
  have hd : 1 ≤ d := Int.natAbs_pos.mpr hh
  have hN : 1 ≤ T.N := hT.2.1
  have hNr : 0 < (T.N : ℝ) := Nat.cast_pos.mpr hN
  have hdN : d * T.N ≤ X := by
    have hcast : (d : ℤ) * (T.N : ℤ) ≤ (X : ℤ) := by simpa only [d, Int.natCast_natAbs] using hhN
    exact_mod_cast hcast
  have hdX : d ≤ X := (show d ≤ d * T.N by simpa using Nat.mul_le_mul_left d hN).trans hdN
  obtain ⟨hΛ, hω⟩ := rank_scales hx p
  have hΛ₁ : 1 ≤ Λ X p := by
    rw [hΛ]
    have h := Real.one_le_rpow hx₁ (show 0 ≤ 21 * ξ p by linarith only [PowerSavingShell.xi_pos p])
    linarith only [h]
  have hwidth₀ : 0 ≤ width := by unfold width fineWidth; rw [hΛ]; positivity
  have hNlarge : 4 * x X ^ (21 * ξ p) ≤ (T.N : ℝ) := calc
    _ ≤ x X ^ (r p - 21 * ξ p) * x X ^ (21 * ξ p) :=
      mul_le_mul_of_nonneg_right (hwidth X (by omega)).le (by positivity)
    _ = x X ^ r p := by rw [← Real.rpow_add hx, sub_add_cancel]
    _ ≤ _ := hT.2.2.2.1
  have hwidthHalf : width ≤ 1 / 2 := by
    unfold width fineWidth
    rw [hΛ, div_le_iff₀ hNr]
    linarith only [hNlarge]
  have hdwidth : (d : ℝ) / x X ≤ width := by
    have hdN' : (d : ℝ) * (T.N : ℝ) ≤ x X := by unfold x; exact_mod_cast hdN
    have hratio : (d : ℝ) / x X ≤ 1 / (T.N : ℝ) :=
      (div_le_div_iff₀ hx hNr).mpr (by simpa only [one_mul] using hdN')
    exact hratio.trans (div_le_div_of_nonneg_right hΛ₁ hNr.le)
  have hbig : (P X : ℝ) * x X ^ (-1 / 2 - 24 * ξ p) / 64 ≤
      (witnessCount (P X) E (d : ℤ) width : ℝ) := calc
    _ = ω X p * goodCountLower X p := by
      rw [hω, goodCountLower, show -1 / 2 - 24 * ξ p = -21 * ξ p + (-1 / 2 - 3 * ξ p) by ring,
        Real.rpow_add hx]
      ring
    _ ≤ ω X p * (Θ.card : ℝ) := mul_le_mul_of_nonneg_left hcount (by rw [hω]; positivity)
    _ ≤ (witnessCount (P X) Θ h width : ℝ) := hwitness
    _ ≤ _ := by
      rw [← witnessCount_natAbs (P X) Θ h width]
      exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hΘE))
  have hsmall := hoccupancy X (by omega) A d width hA hd hdX hwidth₀ hwidthHalf
  rw [max_eq_left hdwidth] at hsmall
  have hlogs : L X ^ 4 ≤ x X ^ ξ p := by simpa using hlog X (by omega)
  have hlength := rank_length_bound p hx hNr hC hlogs hbig hsmall
  have hlarge : 128 * C * x X ^ (2 * δ p + 46 * ξ p) < x X ^ r p := calc
    _ < x X ^ (r p - 2 * δ p - 46 * ξ p) * x X ^ (2 * δ p + 46 * ξ p) :=
      mul_lt_mul_of_pos_right (hpower X (by omega)) (Real.rpow_pos_of_pos hx _)
    _ = _ := by rw [← Real.rpow_add hx]; congr 1; ring
  exact (not_lt_of_ge (hT.2.2.2.1.trans hlength)) hlarge

/-- Under Dirichlet GRH, every `0 < c < 1/6` gives the bound in `Saving c`. -/
theorem ps_rank_range_of : ps_rank_range := by
  intro c hc hc' H
  let p : PSExponents := ⟨c, rankSlack c, hc, hc',
    by unfold rankSlack rangeGap; linarith only [hc'], by unfold rankSlack; linarith⟩
  obtain ⟨X₁, _, hnone⟩ := rank_no_targets H p
  refine ⟨(X₁ : ℝ) + 1, by positivity, ?_⟩
  intro X hX
  have hx : 1 ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hpow : 1 ≤ (X : ℝ) ^ (1 / 2 - c) := Real.one_le_rpow hx (by linarith only [hc'])
  by_cases hlarge : X₁ ≤ X
  · have hcard : (sumFailures X).card < ⌈(X : ℝ) ^ (1 / 2 - c)⌉₊ := by
      by_contra! hge
      obtain ⟨A, hA, hcard⟩ := exists_subset_card_eq hge
      exact hnone X hlarge A ⟨hA, hcard⟩
    have hbound : ((sumFailures X).card : ℝ) < (X : ℝ) ^ (1 / 2 - c) := Nat.lt_ceil.mp hcard
    exact hbound.le.trans (le_mul_of_one_le_left (zero_le_one.trans hpow)
      (by linarith only [Nat.cast_nonneg (α := ℝ) X₁]))
  · calc
      _ ≤ (X : ℝ) + 1 := Exc.card_sumFailures_le X
      _ ≤ (X₁ : ℝ) + 1 := by
        have hX' : (X : ℝ) ≤ (X₁ : ℝ) := Nat.cast_le.mpr (by omega)
        linarith only [hX']
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hpow

end
end Goldbach

import Goldbach.GeneralShell
import Goldbach.PowerSavingRankRange

/-! High-shell mass and occupancy of discrete near-period windows. -/

namespace Goldbach.GeneralTargets

open Finset PowerSavingRankRange
open scoped Classical

lemma shell_subset_grid (X : ℕ) (A : Finset ℕ) (p : PSExponents) : ℋ X A p ⊆ grid (P X) :=
  (filter_subset _ _).trans (filter_subset _ _)

lemma highShell_subset_shell (X : ℕ) (A : Finset ℕ) (p : PSExponents) :
    highShell X A p ⊆ ℋ X A p := filter_subset _ _

/-- Keep a subshell of power-saving mass where all the centered step sums are large. -/
theorem high_shell : HighShell := by
  intro p
  obtain ⟨Xu, hXu, hunit⟩ := ps_unit_on_shell_of p
  have hmargin₁ : 0 < 2 * p.s - 2 * ξ p - coefficientSaving p := by
    unfold coefficientSaving ξ s
    linarith only [p.s_pos]
  let exponent := 1 - a p + p.s + 2 * ξ p
  have hmargin₂ : 0 < dStar p - exponent := by
    have hm := p.margin
    unfold rangeGap at hm
    dsimp [exponent, dStar, w, a, c, ξ, s]
    linarith only [hm, p.s_pos]
  obtain ⟨Xl, _, hlow⟩ := ps_log_budget_of 32 _ 0 hmargin₁
  obtain ⟨Xg, _, hgap⟩ := ps_log_budget_of 2 _ 0 hmargin₂
  refine ⟨max Xu (max Xl Xg), hXu.trans (le_max_left _ _), ?_⟩
  intro X hX A hA hShell hmass
  have hx₁ : 1 ≤ x X := Nat.one_le_cast.mpr (by omega)
  have hx := zero_lt_one.trans_le hx₁
  have hlowMass : gridMean (P X)
      ((ℋ X A p).filter fun k => ¬2 * V X p ≤ ‖F X (α_k X k)‖) (F X) ≤ gapSize X p / 8 := by
    refine (discarded_shell_mean hx hA hShell ((filter_subset _ _).trans (filter_subset _ _)) 0
      (Z := F X) ?_).trans ?_
    · intro k hk
      rw [Real.rpow_zero, mul_one]
      exact (lt_of_not_ge (mem_filter.mp hk).2).le
    · exact mass_budget p hx (C := 4) (K := 8) (by norm_num)
        (by simpa [show (4 : ℝ) * 8 = 32 by norm_num] using hlow X (by omega))
  have hsplit := PowerSavingShell.gridMean_filter_add (P X) (ℋ X A p) (F X)
    (fun k => 2 * V X p ≤ ‖F X (α_k X k)‖)
  change gridMean (P X) (highShell X A p) (F X) + _ = _ at hsplit
  refine ⟨by linarith only [hmass, hlowMass, hsplit], ?_⟩
  intro k hk d hd hdX
  have hks := highShell_subset_shell X A p hk
  have hkgrid : k < P X := mem_range.mp (shell_subset_grid X A p hks)
  have hunitAt : ‖expSum (unitDensity d) (Y X) (α_k X k)‖ ≤ x X ^ exponent :=
    hunit X (by omega) k d hkgrid (mem_filter.mp hks).2 hd hdX
  have hmodelAt : ‖Sg X (α_k X k)‖ ≤ x X ^ exponent := (hShell.2 k hks).trans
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

/-- Count frequencies with large centered step sums in a discrete near-period window. -/
theorem rank_occupancy (H : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℕ) (p : PSExponents) (E₀ : Finset ℕ) (d : ℕ) (t : ℝ),
      3 ≤ X → E₀ ⊆ grid (P X) → 1 ≤ d → d ≤ X →
      (∀ k ∈ E₀, V X p ≤ ‖stepError X d (α_k X k)‖) →
      (witnessCount (P X) E₀ (d : ℤ) t : ℝ) ≤
        C * (P X : ℝ) * x X * L X ^ 4 * max t ((d : ℝ) / x X) / V X p ^ 2 := by
  obtain ⟨C, hC, hstep⟩ := ps_step_window_of H
  refine ⟨64 * C, by positivity, ?_⟩
  intro X p E₀ d t hX hE₀ hd hdX hVAt
  let E := E₀.filter (fun k => torusDist (((d : ℤ) : ℝ) * gridPoint (P X) k) ≤ t)
  let length := rankWindowLength X d t
  let z := max t ((d : ℝ) / x X)
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hP : 0 < (P X : ℝ) := by unfold P; positivity
  have hV : 0 < V X p := Real.rpow_pos_of_pos hx _
  obtain ⟨hlen, hspan, hinv, hcap⟩ := rankWindowLength_bounds (by omega) hd hdX t
  have hl : 0 < (length : ℝ) := Nat.cast_pos.mpr hlen
  have hgrid : E ⊆ grid (P X) := (filter_subset _ _).trans hE₀
  let weight (k : ℕ) := ‖stepError X d (α_k X k) * negativeBlock length ((d : ℝ) * α_k X k)‖ ^ 2
  have hpoint (k : ℕ) (hk : k ∈ E) : (V X p * (length : ℝ) / 2) ^ 2 ≤ weight k := by
    obtain ⟨hkH, hknear⟩ := mem_filter.mp hk
    have ht : torusDist ((d : ℝ) * α_k X k) ≤ t := by simpa only [Int.cast_natCast, α_k] using hknear
    have hwindow := negativeBlock_norm_lower length ((d : ℝ) * α_k X k) (by
      by_cases h : length = 1
      · exact Or.inl h
      · exact Or.inr ((mul_le_mul_of_nonneg_left ht hl.le).trans (hcap (by omega))))
    have hlarge := hVAt k hkH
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

end Goldbach.GeneralTargets

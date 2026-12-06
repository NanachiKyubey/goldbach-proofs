import Goldbach.EnergyKMoment

/-!
# The shell of the `2k`-th moment spectrum

The signed gap of Goldbach failures gives mass `x/2` on the spectrum at `η' = x^(-ξ/(k+1))`
up to the complement, which costs `η' x^(1+ξ'/2) = x^(1-ξ'/2)` with `ξ' = ξ/(k+1)`. The low
arcs and the low part of the high shell cost the same as for `k = 1`, because the spectrum count
`#Spec/P ≤ x^(2ξ-a)` (`specK_card_le`) is the one the case `k = 1` gets from `m ≥ x^a`.
-/

namespace Goldbach.EnergyK

open Finset PowerSavingShell
open scoped Classical

lemma shellK_subset_specK (X : ℕ) (A : Finset ℕ) (p : PSExponents) (k : ℕ) :
    ℋK X A p k ⊆ SpecK X A p k := filter_subset _ _

lemma specK_subset_grid (X : ℕ) (A : Finset ℕ) (p : PSExponents) (k : ℕ) :
    SpecK X A p k ⊆ grid (P X) := filter_subset _ _

lemma shellK_subset_grid (X : ℕ) (A : Finset ℕ) (p : PSExponents) (k : ℕ) :
    ℋK X A p k ⊆ grid (P X) :=
  (shellK_subset_specK X A p k).trans (specK_subset_grid X A p k)

lemma highShellK_subset_shellK (X : ℕ) (A : Finset ℕ) (p : PSExponents) (k : ℕ) :
    highShellK X A p k ⊆ ℋK X A p k := filter_subset _ _

private lemma low_arc_power_k {X : ℕ} {p : PSExponents} (hx : 0 < x X) :
    x X ^ (2 * ξ p - a p) * ((x X ^ ξ p) ^ 2 * (x X * B₀ X p)) =
      x X ^ (1 - (p.s - 4 * ξ p)) := by
  calc
    _ = x X ^ (2 * ξ p - a p) *
        (x X ^ (ξ p * ((2 : ℕ) : ℝ)) * (x X ^ (1 : ℝ) * x X ^ (a p - p.s))) := by
      rw [Real.rpow_mul_natCast hx.le, Real.rpow_one, B₀]
    _ = x X ^ (2 * ξ p - a p + (ξ p * ((2 : ℕ) : ℝ) + (1 + (a p - p.s)))) := by
      rw [← Real.rpow_add hx, ← Real.rpow_add hx, ← Real.rpow_add hx]
    _ = _ := by
      congr 1
      push_cast
      ring

/-- Shell bounds and the retained mass on the shell of the `2k`-th moment spectrum. -/
theorem shell_mass_k (H : DirichletLZerosOnLine) (p : PSExponents) (k : ℕ) :
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X → ∀ A : Finset ℕ, EnergyTargets X A p k →
      ShellBoundsK X A p k ∧ x X / 4 ≤ gridMean (P X) (ℋK X A p k) (F X) := by
  obtain ⟨Xg, hXg, hGapAt⟩ := ps_signed_gap_of ps_log_budget_of H
  obtain ⟨Xa, _, hArcAt⟩ := ps_arc_bounds_of ps_log_budget_of ps_model_weights_of H p
  obtain ⟨Xn, _, hNormAt⟩ := ps_grid_norm_of ps_log_budget_of ps_model_weights_of (specExp p k)
  have hξ : 0 < ξ (specExp p k) / 2 := div_pos (xi_pos _) (by norm_num)
  have hs : 0 < p.s - 4 * ξ p := by unfold ξ s; linarith only [p.s_pos]
  obtain ⟨Xo, _, hOutsideAt⟩ := ps_log_budget_of 8 (ξ (specExp p k) / 2) 0 hξ
  obtain ⟨Xt, _, hLowAt⟩ := ps_log_budget_of 8 (p.s - 4 * ξ p) 0 hs
  let X₁ := max Xg (max Xa (max Xn (max Xo (max Xt k))))
  refine ⟨X₁, hXg.trans (le_max_left _ _), ?_⟩
  intro X hX A hA
  simp only [X₁, max_le_iff] at hX
  obtain ⟨hXg', hXa', hXn', hXo', hXt', hkX⟩ := hX
  have hX3 : 3 ≤ X := hXg.trans hXg'
  have hx := one_le_x (show 1 ≤ X by omega)
  have hxpos : 0 < x X := zero_lt_one.trans_le hx
  have hη : 0 < η X (specExp p k) := Real.rpow_pos_of_pos hxpos _
  have hB₀ : 0 < B₀ X p := Real.rpow_pos_of_pos hxpos _
  have hm := m_pos_of_targets hA
  have hCount := specK_card_le (show 1 ≤ X by omega) hkX hA
  have hTest : x X / 2 ≤ gridMean (P X) (SpecK X A p k) (F X) +
      η X (specExp p k) * gridMean (P X) (grid (P X)) (F X) :=
    spec_test_mass (p := specExp p k) hA.1 hxpos hm (fun n hn => hGapAt X hXg' n (hA.1 hn))
  have hEightOut : 8 ≤ x X ^ (ξ (specExp p k) / 2) := by simpa using hOutsideAt X hXo'
  have hEightLow : 8 ≤ x X ^ (p.s - 4 * ξ p) := by simpa using hLowAt X hXt'
  have hOutside : η X (specExp p k) * gridMean (P X) (grid (P X)) (F X) ≤ x X / 8 := by
    calc
      _ ≤ η X (specExp p k) * x X ^ (1 + ξ (specExp p k) / 2) :=
        mul_le_mul_of_nonneg_left (hNormAt X hXn') hη.le
      _ = x X / x X ^ (ξ (specExp p k) / 2) := by
        rw [η, ← Real.rpow_add hxpos,
          show -ξ (specExp p k) + (1 + ξ (specExp p k) / 2) = 1 - ξ (specExp p k) / 2 by ring,
          Real.rpow_sub hxpos, Real.rpow_one]
      _ ≤ _ := div_le_div_of_nonneg_left hxpos.le (by norm_num) hEightOut
  have hChosen (j : ℕ) := hArcAt X hXa' (α_k X j) _ ((chosenArc X j).property hX3)
  let low := (SpecK X A p k).filter fun j => ¬B₀ X p ≤ B_k X j
  let C := (x X ^ ξ p) ^ 2 * (x X * B₀ X p)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hLowPoint : ∀ j ∈ low, ‖F X (α_k X j)‖ ^ 2 ≤ C := by
    intro j hj
    have hjB : B_k X j ≤ B₀ X p := (lt_of_not_ge (mem_filter.mp hj).2).le
    have hscale := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hjB hxpos.le)
    have hpoint := ((hChosen j).2.2.1).trans (mul_le_mul_of_nonneg_left hscale
      (Real.rpow_nonneg hxpos.le _))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hpoint 2
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ x X * B₀ X p)] at hsq
    exact hsq
  have hLowCard : (low.card : ℝ) / P X ≤ x X ^ (2 * ξ p - a p) :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
      (Nat.cast_nonneg (P X))).trans hCount
  have hLow : gridMean (P X) low (F X) ≤ x X / 8 := by
    unfold gridMean
    calc
      _ ≤ (∑ j ∈ low, C) / (P X : ℝ) :=
        div_le_div_of_nonneg_right (sum_le_sum hLowPoint) (Nat.cast_nonneg _)
      _ = (low.card : ℝ) / P X * C := by rw [sum_const, nsmul_eq_mul, div_mul_eq_mul_div]
      _ ≤ x X ^ (2 * ξ p - a p) * C := mul_le_mul_of_nonneg_right hLowCard hC
      _ = x X ^ (1 - (p.s - 4 * ξ p)) := low_arc_power_k hxpos
      _ ≤ _ := by
        rw [Real.rpow_sub hxpos, Real.rpow_one]
        exact div_le_div_of_nonneg_left hxpos.le (by norm_num) hEightLow
  have hSplit : gridMean (P X) (ℋK X A p k) (F X) + gridMean (P X) low (F X) =
      gridMean (P X) (SpecK X A p k) (F X) :=
    gridMean_filter_add (P X) (SpecK X A p k) (F X) (fun j => B₀ X p ≤ B_k X j)
  refine ⟨⟨hCount, ?_⟩, by linarith only [hTest, hOutside, hLow, hSplit]⟩
  intro j hj
  have hjB : B₀ X p ≤ B_k X j := (mem_filter.mp hj).2
  have hquot : x X / B_k X j ≤ x X ^ (1 - a p + p.s) := by
    calc
      _ ≤ x X / B₀ X p := div_le_div_of_nonneg_left hxpos.le hB₀ hjB
      _ = _ := by
        rw [B₀, show 1 - a p + p.s = 1 - (a p - p.s) by ring,
          Real.rpow_sub hxpos 1 (a p - p.s), Real.rpow_one]
  have hsqrt : Real.sqrt (x X) ≤ x X ^ (1 - a p + p.s) := by
    rw [Real.sqrt_eq_rpow]
    apply Real.rpow_le_rpow_of_exponent_le hx
    unfold a c
    linarith only [p.c_pos, p.s_pos]
  calc
    _ ≤ x X ^ ξ p * max (Real.sqrt (x X)) (x X / B_k X j) := (hChosen j).2.2.2.2
    _ ≤ x X ^ ξ p * x X ^ (1 - a p + p.s) :=
      mul_le_mul_of_nonneg_left (max_le hsqrt hquot) (Real.rpow_nonneg hxpos.le _)
    _ = _ := by rw [← Real.rpow_add hxpos, add_comm]

/-- The spectrum count controls any contribution of size at most `2 x^ell V`. -/
lemma discarded_mean_k {X : ℕ} {E : Finset ℕ} {p : PSExponents} {Z : ℝ → ℂ}
    (hx : 0 < x X) (hc : (E.card : ℝ) / P X ≤ x X ^ (2 * ξ p - a p)) (ell : ℝ)
    (hZ : ∀ j ∈ E, ‖Z (α_k X j)‖ ≤ 2 * x X ^ ell * V X p) :
    gridMean (P X) E Z ≤ 4 * x X ^ (1 - (2 * p.s - 2 * ξ p - 2 * ell)) := by
  calc
    _ ≤ (E.card : ℝ) / P X * (2 * x X ^ ell * V X p) ^ 2 :=
      GeneralTargets.gridMean_le_card_mul
        (fun j hj => pow_le_pow_left₀ (norm_nonneg _) (hZ j hj) 2)
    _ ≤ x X ^ (2 * ξ p - a p) * (2 * x X ^ ell * V X p) ^ 2 :=
      mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ = 4 * ((x X ^ (2 * ξ p - a p) * x X ^ (ell * (2 : ℕ))) *
        x X ^ (dStar p * (2 : ℕ))) := by
      rw [Real.rpow_mul_natCast hx.le, Real.rpow_mul_natCast hx.le, V]
      ring
    _ = _ := by
      rw [← Real.rpow_add hx, ← Real.rpow_add hx]
      unfold dStar w
      congr 2
      push_cast
      ring

/-- Keep a subshell of mass `x/8` where every centered step sum is large. -/
theorem high_shell_k (p : PSExponents) (k : ℕ) : ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ A : Finset ℕ, ShellBoundsK X A p k → x X / 4 ≤ gridMean (P X) (ℋK X A p k) (F X) →
      x X / 8 ≤ gridMean (P X) (highShellK X A p k) (F X) ∧
      ∀ j ∈ highShellK X A p k, ∀ d : ℕ, 1 ≤ d → d ≤ X →
        V X p ≤ ‖stepError X d (α_k X j)‖ := by
  obtain ⟨Xu, hXu, hunit⟩ := ps_unit_on_shell_of p
  have hmargin₁ : 0 < 2 * p.s - 2 * ξ p := by unfold ξ s; linarith only [p.s_pos]
  let exponent := 1 - a p + p.s + 2 * ξ p
  have hmargin₂ : 0 < dStar p - exponent := by
    have hm := p.margin
    unfold rangeGap at hm
    dsimp [exponent, dStar, w, a, c, ξ, s]
    linarith only [hm, p.s_pos]
  obtain ⟨Xl, _, hlow⟩ := ps_log_budget_of 32 _ 0 hmargin₁
  obtain ⟨Xg, _, hgap⟩ := ps_log_budget_of 2 _ 0 hmargin₂
  refine ⟨max Xu (max Xl Xg), hXu.trans (le_max_left _ _), ?_⟩
  intro X hX A hShell hmass
  have hx₁ : 1 ≤ x X := Nat.one_le_cast.mpr (by omega)
  have hx := zero_lt_one.trans_le hx₁
  have hlowMass : gridMean (P X)
      ((ℋK X A p k).filter fun j => ¬2 * V X p ≤ ‖F X (α_k X j)‖) (F X) ≤ x X / 8 := by
    have hc : ((((ℋK X A p k).filter fun j => ¬2 * V X p ≤ ‖F X (α_k X j)‖).card : ℕ) : ℝ) /
        P X ≤ x X ^ (2 * ξ p - a p) :=
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card
        ((filter_subset _ _).trans (shellK_subset_specK X A p k)))) (Nat.cast_nonneg _)).trans
        hShell.1
    refine (discarded_mean_k (Z := F X) hx hc 0 ?_).trans ?_
    · intro j hj
      rw [Real.rpow_zero, mul_one]
      exact (lt_of_not_ge (mem_filter.mp hj).2).le
    · have h32 : 32 ≤ x X ^ (2 * p.s - 2 * ξ p) := by simpa using hlow X (by omega)
      have hexp : (1 - (2 * p.s - 2 * ξ p - 2 * 0) : ℝ) = 1 - (2 * p.s - 2 * ξ p) := by ring
      rw [hexp, Real.rpow_sub hx, Real.rpow_one]
      have hd : x X / x X ^ (2 * p.s - 2 * ξ p) ≤ x X / 32 :=
        div_le_div_of_nonneg_left hx.le (by norm_num) h32
      linarith
  have hsplit := gridMean_filter_add (P X) (ℋK X A p k) (F X)
    (fun j => 2 * V X p ≤ ‖F X (α_k X j)‖)
  change gridMean (P X) (highShellK X A p k) (F X) + _ = _ at hsplit
  refine ⟨by linarith only [hmass, hlowMass, hsplit], ?_⟩
  intro j hj d hd hdX
  have hjs := highShellK_subset_shellK X A p k hj
  have hjgrid : j < P X := mem_range.mp (shellK_subset_grid X A p k hjs)
  have hunitAt : ‖expSum (unitDensity d) (Y X) (α_k X j)‖ ≤ x X ^ exponent :=
    hunit X (by omega) j d hjgrid (mem_filter.mp hjs).2 hd hdX
  have hmodelAt : ‖Sg X (α_k X j)‖ ≤ x X ^ exponent := (hShell.2 j hjs).trans
    (Real.rpow_le_rpow_of_exponent_le hx₁ (by dsimp [exponent]; linarith only [xi_pos p]))
  have htwo : 2 * x X ^ exponent ≤ V X p := calc
    _ ≤ x X ^ (dStar p - exponent) * x X ^ exponent :=
      mul_le_mul_of_nonneg_right (by simpa using hgap X (by omega)) (by positivity)
    _ = _ := by rw [← Real.rpow_add hx, sub_add_cancel, V]
  have hF : F X (α_k X j) =
      stepError X d (α_k X j) + expSum (unitDensity d) (Y X) (α_k X j) - Sg X (α_k X j) := by
    rw [Boxes.centered_eq]
    unfold stepError
    ring
  have hnorm : ‖F X (α_k X j)‖ ≤ ‖stepError X d (α_k X j)‖ + V X p := calc
    _ ≤ ‖stepError X d (α_k X j)‖ + ‖expSum (unitDensity d) (Y X) (α_k X j)‖ +
        ‖Sg X (α_k X j)‖ := by
      rw [hF]
      exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by linarith only [hunitAt, hmodelAt, htwo]
  have hlarge := (mem_filter.mp hj).2
  linarith only [hlarge, hnorm]

end Goldbach.EnergyK

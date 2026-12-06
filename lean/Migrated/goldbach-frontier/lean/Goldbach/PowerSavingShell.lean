import Goldbach.PowerSavingDefs
import Goldbach.PowerSavingShellAuxArc
import Goldbach.PowerSavingShellAuxFourier

/-! The centered exponential sum and its mass on the spectral shell. -/

namespace Goldbach

open Finset PowerSavingShell
open scoped Classical

theorem ps_arc_bounds_of (hLog : ps_log_budget) (hWeights : ps_model_weights) : ps_arc_bounds :=
  arc_bounds hLog hWeights

theorem ps_grid_norm_of (hLog : ps_log_budget) (hWeights : ps_model_weights) : ps_grid_norm := by
  intro p
  obtain ⟨C, hC, hSelberg⟩ := selbergGLog
  let E := 4 * (Real.log 4 + 4) + 4 * C + 36
  have hlog4 := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)
  have hE : 0 < E := by dsimp [E]; positivity
  have hξ : 0 < ξ p / 2 := div_pos (xi_pos p) (by norm_num)
  obtain ⟨X₁, hX₁, hBudget⟩ := hLog E (ξ p / 2) 4 hξ
  refine ⟨X₁, hX₁, ?_⟩
  intro X hX
  have hX1 : 1 ≤ X := by omega
  have hx : 0 < x X := zero_lt_one.trans_le (one_le_x hX1)
  have hL : L X ≤ L X ^ 4 := by
    simpa only [pow_one] using pow_le_pow_right₀ (one_le_L hX1) (by decide : 1 ≤ 4)
  have hY : (Y X : ℝ) = 2 * x X := by simp [Y, x]
  have hR := cutoff_pos hX1
  have hRle := cutoff_le_sqrt hX1
  have hRlog : 1 + Real.log (Q₀ X : ℝ) ≤ L X :=
    one_add_log_le_L hR (hRle.trans ((Real.sqrt_le_self_iff.mpr (Or.inr (one_le_x hX1))).trans (by
      linarith only [hx])))
  have hR2 : (Q₀ X : ℝ) ^ 2 ≤ x X :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hRle 2).trans_eq (Real.sq_sqrt hx.le)
  have hW2 : W X ^ 2 ≤ 9 * L X ^ 4 :=
    (pow_le_pow_left₀ (by unfold W weightBound; positivity) (weight_le hX1) 2).trans_eq (by ring)
  have hError : 2 * ((Q₀ X : ℝ) * W X) ^ 2 ≤ 18 * x X * L X ^ 4 := by
    rw [mul_pow]
    calc
      _ ≤ 2 * (x X * (9 * L X ^ 4)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hR2 hW2 (sq_nonneg _) hx.le) (by norm_num)
      _ = _ := by ring
  have hPrime : ∑ n ∈ Icc 1 (Y X), ‖vM n‖ ^ 2 ≤ 2 * (Real.log 4 + 4) * x X * L X ^ 4 := by
    have hlog : Real.log (Y X : ℝ) ≤ L X ^ 4 := by
      rw [hY]
      exact (show Real.log (2 * x X) ≤ L X by unfold L; linarith).trans hL
    calc
      _ ≤ (Real.log 4 + 4) * (Y X : ℝ) * Real.log (Y X) := Exc.sum_vM_sq_le _
      _ ≤ (Real.log 4 + 4) * (Y X : ℝ) * L X ^ 4 := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = _ := by rw [hY]; ring
  have hModel : ∑ n ∈ Icc 1 (Y X), ‖g X n‖ ^ 2 ≤ (2 * C + 18) * x X * L X ^ 4 := by
    have hG : selbergG (Q₀ X) ≤ C * L X ^ 4 :=
      (hSelberg _ hR).trans (mul_le_mul_of_nonneg_left (hRlog.trans hL) hC.le)
    calc
      _ ≤ (Y X : ℝ) * selbergG (Q₀ X) + 2 * ((Q₀ X : ℝ) * W X) ^ 2 :=
        modelL2Bound (Q₀ X) (Y X) (W X) hR (hWeights _ hR).1
      _ ≤ (Y X : ℝ) * (C * L X ^ 4) + 18 * x X * L X ^ 4 :=
        add_le_add (mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg _)) hError
      _ = _ := by rw [hY]; ring
  have hLoss : E * L X ^ 4 ≤ x X ^ (ξ p / 2) := by
    simpa only [abs_of_pos hE] using hBudget X hX
  calc
    _ = ∑ n ∈ Icc 1 (Y X), ‖f X n‖ ^ 2 := full_grid_mean X
    _ ≤ ∑ n ∈ Icc 1 (Y X), 2 * (‖vM n‖ ^ 2 + ‖g X n‖ ^ 2) := by
      refine sum_le_sum fun n _ => ?_
      simpa only [f, sub_eq_add_neg, norm_neg] using Fourier.norm_add_sq_le_two (vM n) (-g X n)
    _ = 2 * ((∑ n ∈ Icc 1 (Y X), ‖vM n‖ ^ 2) + ∑ n ∈ Icc 1 (Y X), ‖g X n‖ ^ 2) := by
      rw [← mul_sum, sum_add_distrib]
    _ ≤ 2 * (2 * (Real.log 4 + 4) * x X * L X ^ 4 + (2 * C + 18) * x X * L X ^ 4) :=
      mul_le_mul_of_nonneg_left (add_le_add hPrime hModel) (by norm_num)
    _ = (E * L X ^ 4) * x X := by dsimp only [E]; ring
    _ ≤ x X ^ (ξ p / 2) * x X := mul_le_mul_of_nonneg_right hLoss hx.le
    _ = _ := by rw [← Real.rpow_add_one hx.ne', add_comm]

private lemma low_arc_power {X : ℕ} {A : Finset ℕ} {p : PSExponents} (hx : 0 < x X)
    (hA : x X ^ a p ≤ m A) :
    (1 / (η X p ^ 2 * m A)) * ((x X ^ ξ p) ^ 2 * (x X * B₀ X p)) ≤
      x X ^ (1 - (p.s - 4 * ξ p)) := by
  have hη : 0 < η X p := Real.rpow_pos_of_pos hx _
  have hXa : 0 < x X ^ a p := Real.rpow_pos_of_pos hx _
  have hB₀ : 0 < B₀ X p := Real.rpow_pos_of_pos hx _
  have hxb : x X * x X ^ (a p - p.s) = x X ^ (a p - p.s + 1) := by
    rw [mul_comm, ← Real.rpow_add_one hx.ne']
  calc
    _ ≤ (1 / (η X p ^ 2 * x X ^ a p)) * ((x X ^ ξ p) ^ 2 * (x X * B₀ X p)) :=
      mul_le_mul_of_nonneg_right
        (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hA (sq_nonneg _)))
        (by positivity)
    _ = _ := by
      rw [η, B₀, hxb, one_div_mul_eq_div, ← Real.rpow_mul_natCast hx.le,
        ← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx, ← Real.rpow_add hx, ← Real.rpow_sub hx]
      congr 1
      push_cast
      ring

theorem ps_shell_mass_of (hLog : ps_log_budget) (hWeights : ps_model_weights)
    (hGap : ps_signed_gap) : ps_shell_mass := by
  intro H p
  obtain ⟨Xg, hXg, hGapAt⟩ := hGap H
  obtain ⟨Xa, _, hArcAt⟩ := ps_arc_bounds_of hLog hWeights H p
  obtain ⟨Xn, _, hNormAt⟩ := ps_grid_norm_of hLog hWeights p
  have hξ : 0 < ξ p / 2 := div_pos (xi_pos p) (by norm_num)
  have hs : 0 < p.s - 4 * ξ p := by unfold ξ s; linarith only [p.s_pos]
  obtain ⟨Xo, _, hOutsideAt⟩ := hLog 8 (ξ p / 2) 0 hξ
  obtain ⟨Xt, _, hLowAt⟩ := hLog 8 (p.s - 4 * ξ p) 0 hs
  let X₁ := max Xg (max Xa (max Xn (max Xo Xt)))
  refine ⟨X₁, hXg.trans (le_max_left _ _), ?_⟩
  intro X hX A hA
  dsimp only [X₁] at hX
  have hX3 : 3 ≤ X := by omega
  have hx := one_le_x (show 1 ≤ X by omega)
  have hxpos : 0 < x X := zero_lt_one.trans_le hx
  have hη : 0 < η X p := Real.rpow_pos_of_pos hxpos _
  have hB₀ : 0 < B₀ X p := Real.rpow_pos_of_pos hxpos _
  have hAcard : x X ^ a p ≤ m A := by
    unfold m
    rw [hA.2]
    exact Nat.le_ceil _
  have hm : 0 < m A := (Real.rpow_pos_of_pos hxpos _).trans_le hAcard
  have hCount := spec_card_le (p := p) hA.1 hxpos hm
  have hTest := spec_test_mass (p := p) hA.1 hxpos hm (fun n hn =>
    hGapAt X (by omega) n (hA.1 hn))
  have hEightOut : 8 ≤ x X ^ (ξ p / 2) := by simpa using hOutsideAt X (by omega)
  have hEightLow : 8 ≤ x X ^ (p.s - 4 * ξ p) := by simpa using hLowAt X (by omega)
  have hOutside : η X p * gridMean (P X) (grid (P X)) (F X) ≤ x X / 8 := by
    calc
      _ ≤ η X p * x X ^ (1 + ξ p / 2) :=
        mul_le_mul_of_nonneg_left (hNormAt X (by omega)) hη.le
      _ = x X / x X ^ (ξ p / 2) := by
        rw [η, ← Real.rpow_add hxpos, show -ξ p + (1 + ξ p / 2) = 1 - ξ p / 2 by ring,
          Real.rpow_sub hxpos, Real.rpow_one]
      _ ≤ _ := div_le_div_of_nonneg_left hxpos.le (by norm_num) hEightOut
  have hChosen (k : ℕ) := hArcAt X (by omega) (α_k X k) _ ((chosenArc X k).property hX3)
  let low := (Spec X A p).filter fun k => ¬B₀ X p ≤ B_k X k
  let C := (x X ^ ξ p) ^ 2 * (x X * B₀ X p)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hLowPoint : ∀ k ∈ low, ‖F X (α_k X k)‖ ^ 2 ≤ C := by
    intro k hk
    have hkB : B_k X k ≤ B₀ X p := (lt_of_not_ge (mem_filter.mp hk).2).le
    have hscale := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hkB hxpos.le)
    have hpoint := ((hChosen k).2.2.1).trans (mul_le_mul_of_nonneg_left hscale
      (Real.rpow_nonneg hxpos.le _))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hpoint 2
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ x X * B₀ X p)] at hsq
    exact hsq
  have hLowCard : (low.card : ℝ) / P X ≤ 1 / (η X p ^ 2 * m A) :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
      (Nat.cast_nonneg (P X))).trans hCount
  have hLow : gridMean (P X) low (F X) ≤ x X / 8 := by
    unfold gridMean
    calc
      _ ≤ (∑ k ∈ low, C) / (P X : ℝ) :=
        div_le_div_of_nonneg_right (sum_le_sum hLowPoint) (Nat.cast_nonneg _)
      _ = (low.card : ℝ) / P X * C := by rw [sum_const, nsmul_eq_mul, div_mul_eq_mul_div]
      _ ≤ (1 / (η X p ^ 2 * m A)) * C := mul_le_mul_of_nonneg_right hLowCard hC
      _ ≤ x X ^ (1 - (p.s - 4 * ξ p)) := low_arc_power hxpos hAcard
      _ ≤ _ := by
        rw [Real.rpow_sub hxpos, Real.rpow_one]
        exact div_le_div_of_nonneg_left hxpos.le (by norm_num) hEightLow
  have hSplit : gridMean (P X) (ℋ X A p) (F X) + gridMean (P X) low (F X) =
      gridMean (P X) (Spec X A p) (F X) :=
    gridMean_filter_add (P X) (Spec X A p) (F X) (fun k => B₀ X p ≤ B_k X k)
  refine ⟨hCount, by linarith only [hTest, hOutside, hLow, hSplit], ?_⟩
  intro k hk
  have hkB : B₀ X p ≤ B_k X k := (mem_filter.mp hk).2
  have hquot : x X / B_k X k ≤ x X ^ (1 - a p + p.s) := by
    calc
      _ ≤ x X / B₀ X p := div_le_div_of_nonneg_left hxpos.le hB₀ hkB
      _ = _ := by
        rw [B₀, show 1 - a p + p.s = 1 - (a p - p.s) by ring,
          Real.rpow_sub hxpos 1 (a p - p.s), Real.rpow_one]
  have hsqrt : Real.sqrt (x X) ≤ x X ^ (1 - a p + p.s) := by
    rw [Real.sqrt_eq_rpow]
    apply Real.rpow_le_rpow_of_exponent_le hx
    unfold a c
    linarith only [p.c_pos, p.s_pos]
  calc
    _ ≤ x X ^ ξ p * max (Real.sqrt (x X)) (x X / B_k X k) := (hChosen k).2.2.2.2
    _ ≤ x X ^ ξ p * x X ^ (1 - a p + p.s) :=
      mul_le_mul_of_nonneg_left (max_le hsqrt hquot) (Real.rpow_nonneg hxpos.le _)
    _ = _ := by rw [← Real.rpow_add hxpos, add_comm]

end Goldbach

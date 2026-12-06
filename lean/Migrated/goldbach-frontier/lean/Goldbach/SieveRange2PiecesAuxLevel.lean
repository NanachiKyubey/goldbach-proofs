import Goldbach.SieveRange2PiecesAuxBasic
import Batteries.Tactic.OpenPrivate

/-! Estimate Type I at the actual height of the chosen arc. -/

namespace Goldbach
open Finset
open scoped Classical
noncomputable section

open SieveRangePieces (eps_pos one_lt_x one_le_L log_x_le_L bmin_exponent_pos mem_sides_bounds
  sum_dyadic)
open private sides_card_log multiplier_interval block_bound from Goldbach.SieveRangePiecesAuxLevel

theorem sr2_typeI_level_of : sr2_typeI_level := by
  intro p₂
  let p := p₂.primeSide
  have heps := eps_pos p
  obtain ⟨C, hC, hblocks⟩ := ps_multiplier_blocks_of
  obtain ⟨Xd, hXd, hd⟩ := sr_divisor_budget_of (srEps p / 2) (half_pos heps)
  obtain ⟨Xb, _, hb⟩ := ps_log_budget_of 8 (srNu p / 2) 0 (bmin_exponent_pos p)
  obtain ⟨Xl, _, hl⟩ := ps_log_budget_of (128 * C) (srEps p / 2) 3 (half_pos heps)
  refine ⟨max 16 (max Xd (max Xb Xl)), by omega, ?_⟩
  intro X hX k _ hk
  have hX3 : 3 ≤ X := by omega
  have hx := one_lt_x hX3
  have hx0 : 0 < x X := zero_lt_one.trans hx
  let b := B_k X k
  let α := α_k X k
  let H := x X ^ (1 / 2 + srR p)
  let E := x X ^ (srEps p / 2)
  have hE1 : 1 ≤ E := Real.one_le_rpow hx.le (half_pos heps).le
  have hE0 : 0 ≤ E := zero_le_one.trans hE1
  have hH0 : 0 ≤ H := Real.rpow_nonneg hx0.le _
  have hHX : H ≤ x X :=
    (Real.rpow_le_rpow_of_exponent_le hx.le (by unfold srR; linarith
      [p.a_le_third, p.quarter_lt] : 1 / 2 + srR p ≤ 1)).trans_eq (Real.rpow_one _)
  have hB8 : 8 ≤ b := (show 8 ≤ srBmin X p by simpa [srBmin] using hb X (by omega)).trans hk
  have hB1 : 1 ≤ b := by linarith only [hB8]
  have hS : 0 ≤ H + x X / b := add_nonneg hH0 (div_nonneg hx0.le (by linarith only [hB1]))
  have hL0 := zero_le_one.trans (one_le_L hX3)
  have hrange := sr_second_arc_of X α (chosenArc X k).val (by omega) ((chosenArc X k).property hX3)
  obtain ⟨d, hd', hlow, hhigh, hβ⟩ := hrange.2.2
  have hq : 2 ≤ d.q := by
    have hh : (2 : ℝ) ≤ d.q := by change b / 4 ≤ (d.q : ℝ) at hlow; linarith only [hB8, hlow]
    exact_mod_cast hh
  let F := fun n : ℕ => if n ∈ Icc 1 (Y X) then
    (sr2TypeICoeff X p₂ n : ℂ) *
      ∑ u ∈ Ioc (X / 4 / n) (X / 2 / n), e ((n : ℝ) * u * α) else 0
  have hf : sr2TypeI X p₂ α = ∑ n ∈ Icc 1 (Y X), F n := by
    refine sum_congr rfl fun n hn => ?_
    simp only [F, if_pos hn]
  have hsupport (n : ℕ) (hn : n ∉ Icc 1 (Y X)) : F n = 0 := if_neg hn
  have hgap (K : ℕ) (hK : K ∈ srSides X) :
      ‖∑ n ∈ J_N K, F n‖ ≤ 64 * C * L X ^ 2 * E * (H + x X / b) := by
    have hK0 := (mem_sides_bounds hK).1
    have hR : 0 ≤ 64 * C * L X ^ 2 * E * (H + x X / b) :=
      mul_nonneg (by positivity) hS
    by_cases hKH : (K : ℝ) ≤ H
    · have hKX : K ≤ X := Nat.cast_le.mp (hKH.trans hHX)
      calc
        _ ≤ ∑ n ∈ J_N K, (2 * L X * E) * geomMajorant (X / K) ((n : ℝ) * α) := by
          apply norm_sum_le_of_le
          intro n hn
          by_cases hn' : n ∈ Icc 1 (Y X)
          · have hn1 := (mem_Icc.mp hn').1
            have hn4 : n ≤ 4 * X := by have := (mem_Icc.mp hn').2; unfold Y at this; omega
            have hdiv := hd X (by omega) n hn1 hn4
            have hcoef : |sr2TypeICoeff X p₂ n| ≤ 2 * L X * E := by
              calc
                _ ≤ Real.log (x X) * (1 + (n.divisors.card : ℝ)) :=
                  (sr2_typeI_coeff_of X p₂ hX3 n hn1).1
                _ ≤ L X * (1 + E) :=
                  mul_le_mul (log_x_le_L hX3) (add_le_add le_rfl hdiv) (by positivity) hL0
                _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hE1 hL0]
            simp only [F, if_pos hn', norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul hcoef (multiplier_interval hK0 (mem_Ico.mp hn).1 α)
              (norm_nonneg _) (by positivity)
          · rw [hsupport n hn', norm_zero]
            exact mul_nonneg (by positivity) (TypeI.geomMajorant_nonneg _ _)
        _ ≤ (2 * L X * E) * (32 * C * L X * ((K : ℝ) + x X / b)) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (block_bound hX3 hK0 hKX hB1 hd' hq hlow hhigh hβ
            hC hblocks) (by positivity)
        _ ≤ _ := by
          have hh := mul_le_mul_of_nonneg_left (add_le_add_right hKH (x X / b))
            (show 0 ≤ (2 * L X * E) * (32 * C * L X) by positivity)
          nlinarith only [hh]
    · have hz : (∑ n ∈ J_N K, F n) = 0 := by
        apply sum_eq_zero
        intro n hn
        by_cases hn' : n ∈ Icc 1 (Y X)
        · have hcoe : sr2TypeICoeff X p₂ n = 0 := by
            by_contra h
            exact hKH ((Nat.cast_le.mpr (mem_Ico.mp hn).1).trans
              ((sr2_typeI_coeff_of X p₂ hX3 n (mem_Icc.mp hn').1).2 h))
          simp [F, hcoe]
        · exact hsupport n hn'
      simpa only [hz, norm_zero] using hR
  have hLbudget : (128 * C) * L X ^ 3 ≤ E := by
    simpa [abs_of_pos (show 0 < 128 * C by positivity)] using hl X (by omega)
  rw [hf, sum_dyadic X F hsupport]
  calc
    _ ≤ ∑ K ∈ srSides X, 64 * C * L X ^ 2 * E * (H + x X / b) :=
      norm_sum_le_of_le _ hgap
    _ ≤ ((128 * C) * L X ^ 3) * E * (H + x X / b) := by
      rw [sum_const, nsmul_eq_mul]
      have hh := mul_le_mul_of_nonneg_right (sides_card_log hX3)
        (show 0 ≤ 64 * C * L X ^ 2 * E * (H + x X / b) by positivity)
      nlinarith only [hh]
    _ ≤ E * E * (H + x X / b) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLbudget hE0) hS
    _ = _ := by
      dsimp only [E, H, b]
      rw [← Real.rpow_add hx0, add_halves]

end
end Goldbach

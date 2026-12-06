import Goldbach.DoubleSieve4PiecesAuxCoeffs
import Batteries.Tactic.OpenPrivate

/-! Apply the second-arc multiplier bound to each coefficient interval, for either weight. -/

namespace Goldbach
open Finset
open scoped Classical
noncomputable section

open SieveRangePieces (eps_pos one_lt_x one_le_L log_x_le_L bmin_exponent_pos mem_sides_bounds
  sum_dyadic)
open private sides_card_log interval_norm block_bound from Goldbach.SieveRangePiecesAuxLevel

namespace DoubleSieve4Pieces

private theorem interval_part_norm {plus : Bool} {X K n : ℕ} (hK : 0 < K) (hn : K ≤ n) (α : ℝ)
    (v : IntervalPart) :
    ‖∑ u ∈ Ioc (dsLo plus X / n) (dsHi plus X / n),
        (partValue u v : ℂ) * e ((n : ℝ) * u * α)‖ ≤
      |v.2| * geomMajorant (X / K) ((n : ℝ) * α) := by
  let lo := max (dsLo plus X / n) v.1.1
  let hi := min (dsHi plus X / n) v.1.2
  have hfilter : (Ioc (dsLo plus X / n) (dsHi plus X / n)).filter
      (fun u => v.1.1 < u ∧ u ≤ v.1.2) = Ioc lo hi := by
    ext u
    simp only [lo, hi, mem_filter, mem_Ioc, max_lt_iff, le_min_iff]
    tauto
  have he : (∑ u ∈ Ioc (dsLo plus X / n) (dsHi plus X / n),
      (partValue u v : ℂ) * e ((n : ℝ) * u * α)) =
      (v.2 : ℂ) * ∑ u ∈ Ioc lo hi, e ((u : ℝ) * ((n : ℝ) * α)) := by
    rw [mul_sum, ← hfilter, sum_filter]
    refine sum_congr rfl fun u _ => ?_
    by_cases hu : v.1.1 < u ∧ u ≤ v.1.2
    · simp only [partValue, if_pos hu]
      rw [mul_left_comm (u : ℝ) (n : ℝ), ← mul_assoc]
    · simp [partValue, hu]
  have hlen : hi - lo ≤ X / K := by
    refine (Nat.sub_le _ _).trans ((min_le_left _ _).trans ?_)
    apply (Nat.le_div_iff_mul_le hK).mpr
    exact ((Nat.mul_le_mul_left _ hn).trans (Nat.div_mul_le_self _ _)).trans (hi_le plus X)
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (interval_norm lo hi (X / K) _ hlen) (abs_nonneg _)

private theorem interval_parts_norm {plus : Bool} {X K n : ℕ} (hK : 0 < K) (hn : K ≤ n)
    (α : ℝ) (parts : List IntervalPart) :
    ‖∑ u ∈ Ioc (dsLo plus X / n) (dsHi plus X / n),
        (partSum parts u : ℂ) * e ((n : ℝ) * u * α)‖ ≤
      partMass parts * geomMajorant (X / K) ((n : ℝ) * α) := by
  induction parts with
  | nil => simp [partSum, partMass]
  | cons v vs ih =>
    have he : (∑ u ∈ Ioc (dsLo plus X / n) (dsHi plus X / n),
        (partSum (v :: vs) u : ℂ) * e ((n : ℝ) * u * α)) =
        (∑ u ∈ Ioc (dsLo plus X / n) (dsHi plus X / n),
          (partValue u v : ℂ) * e ((n : ℝ) * u * α)) +
        ∑ u ∈ Ioc (dsLo plus X / n) (dsHi plus X / n),
          (partSum vs u : ℂ) * e ((n : ℝ) * u * α) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun u _ => ?_
      change ((partValue u v + partSum vs u : ℝ) : ℂ) * _ = _
      rw [Complex.ofReal_add, add_mul]
    rw [he]
    change ‖_ + _‖ ≤ (|v.2| + partMass vs) * _
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (interval_part_norm hK hn α v) ih)

end DoubleSieve4Pieces

open DoubleSieve4Pieces

theorem ds4_typeI_level_of : ds4_typeI_level := by
  intro τ hτ plus p₃
  let p := p₃.primeSide
  let ε := srEps p
  have heps : 0 < ε := eps_pos p
  obtain ⟨C₀, hC₀, hcoeff⟩ := ds4_typeI_coeff_of
  obtain ⟨Xc, _, hc⟩ := hcoeff τ hτ plus p₃
  obtain ⟨C₁, hC₁, hblocks⟩ := ps_multiplier_blocks_of
  let C := 256 * C₀ * C₁
  have hC : 0 < C := by dsimp only [C]; positivity
  obtain ⟨Xd, _, hd⟩ := sr_divisor_budget_of (ε / 6) (by positivity)
  obtain ⟨Xb, _, hb⟩ := ps_log_budget_of 8 (srNu p / 2) 0 (bmin_exponent_pos p)
  obtain ⟨Xl, _, hl⟩ := ps_log_budget_of (2 * C) (ε / 2) 3 (half_pos heps)
  refine ⟨max 16 (max Xc (max Xd (max Xb Xl))), by omega, ?_⟩
  intro X hX k _ hk
  have hX3 : 3 ≤ X := by omega
  have hx := one_lt_x hX3
  have hx0 := zero_lt_one.trans hx
  let b := B_k X k
  let α := α_k X k
  let H := x X ^ (ds4Level + srR p)
  let E := x X ^ (ε / 2)
  let D := x X ^ (ε / 6)
  have hE0 : 0 ≤ E := Real.rpow_nonneg hx0.le _
  have hD1 : 1 ≤ D := Real.one_le_rpow hx.le (by positivity)
  have hDpow : D ^ 3 = E := by
    dsimp only [D, E]
    rw [← Real.rpow_mul_natCast hx0.le]
    congr 1
    norm_num
    ring
  have hH0 : 0 ≤ H := Real.rpow_nonneg hx0.le _
  have hHX : H ≤ x X :=
    (Real.rpow_le_rpow_of_exponent_le hx.le (by unfold ds4Level srR; linarith
      only [p.a_le_third, p.quarter_lt] : ds4Level + srR p ≤ 1)).trans_eq (Real.rpow_one _)
  have hB8 : 8 ≤ b := (show 8 ≤ srBmin X p by simpa [srBmin] using hb X (by omega)).trans hk
  have hB1 : 1 ≤ b := by linarith only [hB8]
  have hS : 0 ≤ H + x X / b := add_nonneg hH0 (div_nonneg hx0.le (by linarith only [hB1]))
  have hL0 := zero_le_one.trans (one_le_L hX3)
  have hrange := sr_second_arc_of X α (chosenArc X k).val (by omega) ((chosenArc X k).property hX3)
  obtain ⟨d, hd', hlow, hhigh, hβ⟩ := hrange.2.2
  have hq : 2 ≤ d.q := by
    have hh : (2 : ℝ) ≤ d.q := by change b / 4 ≤ (d.q : ℝ) at hlow; linarith only [hB8, hlow]
    exact_mod_cast hh
  have hcoefBound (n : ℕ) (hn : n ∈ Icc 1 (Y X)) :
      C₀ * Real.log (x X) * (1 + (n.divisors.card : ℝ)) ^ 3 ≤ 8 * C₀ * L X * E := by
    have hn4 : n ≤ 4 * X := by have := (mem_Icc.mp hn).2; unfold Y at this; omega
    have hdiv := hd X (by omega) n (mem_Icc.mp hn).1 hn4
    have hD : 1 + (n.divisors.card : ℝ) ≤ 2 * D := by
      change (n.divisors.card : ℝ) ≤ D at hdiv
      linarith only [hdiv, hD1]
    calc
      _ ≤ C₀ * L X * (2 * D) ^ 3 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (log_x_le_L hX3) hC₀.le)
          (pow_le_pow_left₀ (by positivity) hD 3) (by positivity) (mul_nonneg hC₀.le hL0)
      _ = _ := by rw [mul_pow, hDpow]; ring
  let F := fun n : ℕ => if n ∈ Icc 1 (Y X) then
    ∑ u ∈ Ioc (dsLo plus X / n) (dsHi plus X / n),
      (ds4TypeICoeff τ plus X p₃ n u : ℂ) * e ((n : ℝ) * u * α) else 0
  have hf : ds4TypeI τ plus X p₃ α = ∑ n ∈ Icc 1 (Y X), F n := by
    refine sum_congr rfl fun n hn => ?_
    simp only [F, if_pos hn]
  have hsupport (n : ℕ) (hn : n ∉ Icc 1 (Y X)) : F n = 0 := if_neg hn
  have hgap (K : ℕ) (hK : K ∈ srSides X) :
      ‖∑ n ∈ J_N K, F n‖ ≤ C * L X ^ 2 * E * (H + x X / b) := by
    have hK0 := (mem_sides_bounds hK).1
    have hR : 0 ≤ C * L X ^ 2 * E * (H + x X / b) := mul_nonneg (by positivity) hS
    by_cases hKH : (K : ℝ) ≤ H
    · have hKX : K ≤ X := Nat.cast_le.mp (hKH.trans hHX)
      calc
        _ ≤ ∑ n ∈ J_N K, (8 * C₀ * L X * E) * geomMajorant (X / K) ((n : ℝ) * α) := by
          apply norm_sum_le_of_le
          intro n hn
          by_cases hn' : n ∈ Icc 1 (Y X)
          · obtain ⟨_, parts, hmass, hvals⟩ := hc X (by omega) n hn'
            have he : F n = ∑ u ∈ Ioc (dsLo plus X / n) (dsHi plus X / n),
                (partSum parts u : ℂ) * e ((n : ℝ) * u * α) := by
              simp only [F, if_pos hn']
              refine sum_congr rfl fun u hu => ?_
              have hv : ds4TypeICoeff τ plus X p₃ n u = partSum parts u := hvals u hu
              rw [hv]
            rw [he]
            exact (interval_parts_norm hK0 (mem_Ico.mp hn).1 α parts).trans
              (mul_le_mul_of_nonneg_right (hmass.trans (hcoefBound n hn'))
                (TypeI.geomMajorant_nonneg _ _))
          · rw [hsupport n hn', norm_zero]
            exact mul_nonneg (by positivity) (TypeI.geomMajorant_nonneg _ _)
        _ ≤ (8 * C₀ * L X * E) * (32 * C₁ * L X * ((K : ℝ) + x X / b)) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (block_bound hX3 hK0 hKX hB1 hd' hq hlow hhigh hβ
            hC₁ hblocks) (by positivity)
        _ ≤ _ := by
          have hh := mul_le_mul_of_nonneg_left (add_le_add_right hKH (x X / b))
            (show 0 ≤ (8 * C₀ * L X * E) * (32 * C₁ * L X) by positivity)
          dsimp only [C]
          nlinarith only [hh]
    · have hz : (∑ n ∈ J_N K, F n) = 0 := by
        apply sum_eq_zero
        intro n hn
        by_cases hn' : n ∈ Icc 1 (Y X)
        · simp only [F, if_pos hn']
          refine sum_eq_zero fun u hu => ?_
          have hcoe : ds4TypeICoeff τ plus X p₃ n u = 0 := by
            by_contra h
            exact hKH ((Nat.cast_le.mpr (mem_Ico.mp hn).1).trans
              ((hc X (by omega) n hn').1 u hu h))
          simp [hcoe]
        · exact hsupport n hn'
      simpa only [hz, norm_zero] using hR
  have hLbudget : (2 * C) * L X ^ 3 ≤ E := by
    simpa [abs_of_pos (show 0 < 2 * C by positivity)] using hl X (by omega)
  rw [hf, sum_dyadic X F hsupport]
  calc
    _ ≤ ∑ K ∈ srSides X, C * L X ^ 2 * E * (H + x X / b) := norm_sum_le_of_le _ hgap
    _ ≤ ((2 * C) * L X ^ 3) * E * (H + x X / b) := by
      rw [sum_const, nsmul_eq_mul]
      have hh := mul_le_mul_of_nonneg_right (sides_card_log hX3)
        (show 0 ≤ C * L X ^ 2 * E * (H + x X / b) by positivity)
      nlinarith only [hh]
    _ ≤ E * E * (H + x X / b) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLbudget hE0) hS
    _ = _ := by
      dsimp only [E, ε, H, b, p]
      rw [← Real.rpow_add hx0, add_halves]

end
end Goldbach

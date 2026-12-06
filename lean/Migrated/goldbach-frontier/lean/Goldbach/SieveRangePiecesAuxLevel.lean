import Goldbach.SieveRangePiecesAuxBasic
import Goldbach.PowerSavingTypeI

/-! Estimate Type I on the second arc at the actual frequency level. -/

namespace Goldbach
open Finset
open scoped Classical
noncomputable section

namespace SieveRangePieces

theorem bmin_exponent_pos (p : SRParams) : 0 < srNu p / 2 := by
  unfold srNu
  linarith [p.quarter_lt]

theorem bmin_ge_one {X : ℕ} (hX : 3 ≤ X) (p : SRParams) : 1 ≤ srBmin X p :=
  Real.one_le_rpow (one_lt_x hX).le (bmin_exponent_pos p).le

private theorem sides_card_log {X : ℕ} (hX : 3 ≤ X) : ((srSides X).card : ℝ) ≤ 2 * L X := by
  have hcount : (srSides X).card ≤ dyadicLevels (Y X) :=
    card_image_le.trans_eq (card_range _)
  have hY : Y X ≠ 0 := by unfold Y; omega
  have hlog := Real.natLog_le_logb (Y X) 2
  have hl2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog0 : 0 ≤ Real.log (2 * x X) := by
    have hx := one_lt_x hX
    exact Real.log_nonneg (by linarith only [hx])
  have hlogY : Real.log (2 * x X) / Real.log 2 ≤ 2 * Real.log (2 * x X) := by
    apply (div_le_iff₀ (by linarith only [hl2])).mpr
    have hp := mul_le_mul_of_nonneg_left hl2
      (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hlog0)
    linarith only [hp]
  change (Nat.log 2 (Y X) : ℝ) ≤ Real.log (Y X) / Real.log 2 at hlog
  have hcast : (Y X : ℝ) = 2 * x X := by simp [Y, x]
  rw [hcast] at hlog
  rw [dyadicLevels, if_neg hY] at hcount
  calc
    _ ≤ (Nat.log 2 (Y X) : ℝ) + 1 := by exact_mod_cast hcount
    _ ≤ 2 * L X := by unfold L; linarith only [hlog, hlogY]

private theorem interval_norm (lo hi cap : ℕ) (y : ℝ) (hlen : hi - lo ≤ cap) :
    ‖∑ u ∈ Ioc lo hi, e ((u : ℝ) * y)‖ ≤ geomMajorant cap y := by
  have he : (∑ u ∈ Ioc lo hi, e ((u : ℝ) * y)) = intervalGeom (lo + 1 : ℤ) (hi - lo) y := by
    unfold intervalGeom
    apply sum_nbij' (fun n : ℕ => (n : ℤ)) Int.toNat
    · intro n hn
      obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hn
      exact mem_Ico.mpr ⟨by omega, by omega⟩
    · intro n hn
      obtain ⟨hlo, hhi⟩ := mem_Ico.mp hn
      exact mem_Ioc.mpr ⟨by omega, by omega⟩
    · simp
    · intro n hn
      have hlo := (mem_Ico.mp hn).1
      exact Int.toNat_of_nonneg (by omega)
    · simp
  rw [he, geomMajorant]
  obtain ⟨htriv, hgeom⟩ := ps_interval_geom_of (lo + 1 : ℤ) (hi - lo) y
  have hcap := htriv.trans (Nat.cast_le.mpr hlen)
  split_ifs with h
  · exact hcap
  · exact le_min hcap (hgeom (lt_of_le_of_ne (abs_nonneg _) (Ne.symm h)))

private theorem multiplier_interval {X K n : ℕ} (hK : 0 < K) (hn : K ≤ n) (α : ℝ) :
    ‖∑ u ∈ Ioc (X / 4 / n) (X / 2 / n), e ((n : ℝ) * u * α)‖ ≤
      geomMajorant (X / K) ((n : ℝ) * α) := by
  have hlen : X / 2 / n - X / 4 / n ≤ X / K := by
    apply (Nat.sub_le _ _).trans
    apply (Nat.le_div_iff_mul_le hK).mpr
    exact ((Nat.mul_le_mul_left _ hn).trans (Nat.div_mul_le_self _ _)).trans
      (Nat.div_le_self _ _)
  convert interval_norm (X / 4 / n) (X / 2 / n) (X / K) ((n : ℝ) * α) hlen using 2
  refine sum_congr rfl fun u _ => ?_
  congr 1
  ring

private theorem level_terms {X K q : ℕ} (hX : 3 ≤ X) (hq : 2 ≤ q) {b : ℝ}
    (hb : 1 ≤ b) (hlo : b / 4 ≤ (q : ℝ)) (hhi : (q : ℝ) ≤ 9 * x X / b) :
    (q : ℝ) * (1 + Real.log q) + (↑(2 * K : ℕ) : ℝ) * (1 + Real.log q) +
        (↑(2 * K : ℕ) : ℝ) * (↑(X / K : ℕ) : ℝ) / q ≤
      32 * L X * ((K : ℝ) + x X / b) := by
  have hx : 3 ≤ x X := by unfold x; exact_mod_cast hX
  have hb0 : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hq0 : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL := one_le_L hX
  have hL0 : 0 ≤ L X := zero_le_one.trans hL
  have hxb : 0 ≤ x X / b := by positivity [show 0 ≤ x X by linarith only [hx]]
  have hqX : (q : ℝ) ≤ (2 * x X) ^ 2 := by
    calc
      _ ≤ 9 * x X / b := hhi
      _ ≤ 9 * x X := div_le_self (by positivity [show 0 ≤ x X by linarith only [hx]]) hb
      _ ≤ _ := by nlinarith only [hx, sq_nonneg (x X - 3)]
  have hlog := Real.log_le_log hq0 hqX
  rw [Real.log_pow] at hlog
  have hlog' : 1 + Real.log q ≤ 2 * L X := by unfold L; norm_num at hlog; linarith only [hlog]
  have hdiv : (↑(2 * K : ℕ) : ℝ) * (↑(X / K : ℕ) : ℝ) ≤ 2 * x X := by
    have h := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self X K)
    rw [Nat.mul_comm (X / K) K, ← mul_assoc] at h
    unfold x
    exact_mod_cast h
  have hfrac : (2 * x X) / q ≤ 8 * (x X / b) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hq0 hb0]
    have h := mul_le_mul_of_nonneg_left (show b ≤ 4 * q by linarith only [hlo])
      (show 0 ≤ 2 * x X by linarith only [hx])
    linarith only [h]
  have ht1 := mul_le_mul (show (q : ℝ) ≤ 9 * (x X / b) by simpa [mul_div_assoc] using hhi)
    hlog' (by linarith only [Real.log_natCast_nonneg q]) (by positivity)
  have ht2 := mul_le_mul_of_nonneg_left hlog' (Nat.cast_nonneg (α := ℝ) (2 * K))
  have ht3 := (div_le_div_of_nonneg_right hdiv hq0.le).trans hfrac
  have h₃ := mul_le_mul_of_nonneg_right hL hxb
  have h₄ := mul_nonneg hL0 (Nat.cast_nonneg (α := ℝ) K)
  have h₅ := mul_nonneg hL0 hxb
  push_cast at ht2 ht3 ⊢
  nlinarith only [ht1, ht2, ht3, h₃, h₄, h₅]

private theorem block_bound {X K : ℕ} (hX : 3 ≤ X) (hK : 0 < K) (hKX : K ≤ X)
    {α b : ℝ} (hb : 1 ≤ b) {d : ArcData} {order : ℕ} (hd : Arc order α d) (hq : 2 ≤ d.q)
    (hlow : b / 4 ≤ (d.q : ℝ)) (hhigh : (d.q : ℝ) ≤ 9 * x X / b)
    (hβ : |d.β| ≤ 1 / (d.q : ℝ) ^ 2)
    {C : ℝ} (hC : 0 < C)
    (hblocks : ∀ (t length count num : ℕ) (i : ℤ) (γ : ℝ),
      2 ≤ t → 1 ≤ length → num.Coprime t → |γ| ≤ 1 / (t : ℝ) ^ 2 →
      let α := (num : ℝ) / t + i + γ
      (∑ k ∈ Icc 1 count, geomMajorant length ((k : ℝ) * α)) ≤
        C * ((t : ℝ) * (1 + Real.log t) + (count : ℝ) * (1 + Real.log t) +
          (count : ℝ) * length / t)) :
    (∑ n ∈ J_N K, geomMajorant (X / K) ((n : ℝ) * α)) ≤
      32 * C * L X * ((K : ℝ) + x X / b) := by
  have hs : J_N K ⊆ Icc 1 (2 * K) := by
    intro n hn
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp hn
    exact mem_Icc.mpr ⟨hK.trans_le hlo, hhi.le⟩
  have hlen : 1 ≤ X / K := (Nat.le_div_iff_mul_le hK).mpr (by simpa using hKX)
  have he : α = (d.num : ℝ) / d.q + d.shift + d.β := by rw [hd.2.2.2.2]; ring
  calc
    _ ≤ ∑ n ∈ Icc 1 (2 * K), geomMajorant (X / K) ((n : ℝ) * α) :=
      sum_le_sum_of_subset_of_nonneg hs fun n _ _ => TypeI.geomMajorant_nonneg _ _
    _ ≤ _ := by
      rw [he]
      refine (hblocks d.q (X / K) (2 * K) d.num d.shift d.β hq hlen hd.2.2.1 hβ).trans ?_
      calc
        _ ≤ C * (32 * L X * ((K : ℝ) + x X / b)) :=
          mul_le_mul_of_nonneg_left (level_terms (K := K) hX hq hb hlow hhigh) hC.le
        _ = _ := by ring

end SieveRangePieces

open SieveRangePieces

theorem sr_typeI_level_of (divs : sr_divisor_budget) (secondArc : sr_second_arc) :
    sr_typeI_level := by
  intro p
  have heps := eps_pos p
  obtain ⟨C, hC, hblocks⟩ := ps_multiplier_blocks_of
  obtain ⟨Xd, hXd, hd⟩ := divs (srEps p / 2) (half_pos heps)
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
  have hrange := secondArc X α (chosenArc X k).val (by omega) ((chosenArc X k).property hX3)
  obtain ⟨d, hd', hlow, hhigh, hβ⟩ := hrange.2.2
  have hq : 2 ≤ d.q := by
    have hh : (2 : ℝ) ≤ d.q := by change b / 4 ≤ (d.q : ℝ) at hlow; linarith only [hB8, hlow]
    exact_mod_cast hh
  let F := fun n : ℕ => if n ∈ Icc 1 (Y X) then
    (srTypeICoeff X p n : ℂ) *
      ∑ u ∈ Ioc (X / 4 / n) (X / 2 / n), e ((n : ℝ) * u * α) else 0
  have hf : srTypeI X p α = ∑ n ∈ Icc 1 (Y X), F n := by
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
            have hcoef : |srTypeICoeff X p n| ≤ 2 * L X * E := by
              calc
                _ ≤ Real.log (x X) * (1 + (n.divisors.card : ℝ)) :=
                  (sr_typeI_coeff_of X p hX3 n hn1).1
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
        · have hcoe : srTypeICoeff X p n = 0 := by
            by_contra h
            exact hKH ((Nat.cast_le.mpr (mem_Ico.mp hn).1).trans
              ((sr_typeI_coeff_of X p hX3 n (mem_Icc.mp hn').1).2 h))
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

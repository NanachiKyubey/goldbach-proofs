import Goldbach.PowerSavingDefs
import Goldbach.PowerSavingTypeIAuxArc
import Goldbach.PowerSavingTypeIAuxEstimate

/-! §3 of the power-saving proof: the exact Heath–Brown partition and Type I disposal. -/

namespace Goldbach

open Finset
open scoped Classical

noncomputable section

theorem ps_hb_boxes_of : ps_hb_boxes := TypeI.hb_boxes

theorem ps_second_arc_of : ps_second_arc := TypeI.second_arc

theorem ps_multiplier_blocks_of : ps_multiplier_blocks := TypeI.multiplier_blocks

private theorem short_margin (p : PSExponents) : 0 < dStar p - u p := by
  simp only [dStar, w, u, a, c]
  linarith [p.c_pos, p.s_pos]

private theorem long_margin (p : PSExponents) :
    max (1 - b p) (1 - (a p - p.s)) + ξ p ≤ dStar p := by
  have hm := p.margin
  rw [rangeGap] at hm
  rw [← le_sub_iff_add_le]
  apply max_le <;> simp only [b, a, c, ξ, s, dStar, w] <;> linarith [p.s_pos]

private theorem multiplier_terms_le {X : ℕ} (p : PSExponents) (hX : 3 ≤ X)
    {t D : ℕ} (ht : 2 ≤ t) (hD : 0 < D) (hDlarge : x X ^ b p ≤ (D : ℝ))
    (hB : 1 ≤ B₀ X p) (htLower : 3 * B₀ X p / 4 ≤ (t : ℝ))
    (htUpper : (t : ℝ) ≤ 5 * x X / B₀ X p) :
    (t : ℝ) * (1 + Real.log t) + ((Y X / D : ℕ) : ℝ) * (1 + Real.log t) +
      ((Y X / D : ℕ) : ℝ) * D / t ≤
      30 * L X * x X ^ max (1 - b p) (1 - (a p - p.s)) := by
  let N := Y X / D
  let H := 1 + Real.log (t : ℝ)
  let M := x X ^ max (1 - b p) (1 - (a p - p.s))
  have hx3 : 3 ≤ x X := by unfold x; exact_mod_cast hX
  have hx1 : 1 ≤ x X := by linarith only [hx3]
  have hx0 : 0 < x X := by linarith only [hx3]
  have hBpos : 0 < B₀ X p := zero_lt_one.trans_le hB
  have hDt : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
  have htpos : 0 < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM : 0 < M := Real.rpow_pos_of_pos hx0 _
  have hXB : x X / B₀ X p ≤ M := by
    calc
      _ = x X ^ (1 - (a p - p.s)) := by
        rw [Real.rpow_sub hx0 (1 : ℝ) (a p - p.s), Real.rpow_one, B₀]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 (le_max_right _ _)
  have hXD : x X / D ≤ M := by
    calc
      _ ≤ x X / x X ^ b p :=
        div_le_div_of_nonneg_left hx0.le (Real.rpow_pos_of_pos hx0 _) hDlarge
      _ = x X ^ (1 - b p) := by rw [Real.rpow_sub hx0, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 (le_max_left _ _)
  have htM : (t : ℝ) ≤ 5 * M := by
    rw [mul_div_assoc] at htUpper
    exact htUpper.trans (mul_le_mul_of_nonneg_left hXB (by norm_num))
  have hND : (N : ℝ) * (D : ℝ) ≤ 2 * x X := by
    have hn : N * D ≤ Y X := Nat.div_mul_le_self _ _
    unfold x Y at *
    exact_mod_cast hn
  have hNM : (N : ℝ) ≤ 2 * M := by
    have hh := (le_div_iff₀ hDt).mpr hND
    rw [mul_div_assoc] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hXD (by norm_num))
  have hNT : (N : ℝ) * D / t ≤ 3 * M := by
    calc
      _ ≤ 2 * x X / t := div_le_div_of_nonneg_right hND htpos.le
      _ ≤ 3 * (x X / B₀ X p) := by
        rw [← mul_div_assoc, div_le_div_iff₀ htpos hBpos]
        have hh : B₀ X p ≤ (3 : ℝ) / 2 * t := by linarith only [htLower, htpos]
        have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2 * x X by positivity)
        linarith only [hh']
      _ ≤ _ := mul_le_mul_of_nonneg_left hXB (by norm_num)
  have htX : (t : ℝ) ≤ 5 * x X := by
    have hh := div_le_div_of_nonneg_left (show 0 ≤ 5 * x X by positivity)
      (show 0 < (1 : ℝ) by norm_num) hB
    exact htUpper.trans (by simpa using hh)
  have hH : 1 ≤ H := by
    dsimp [H]
    linarith only [Real.log_natCast_nonneg t]
  have hHL : H ≤ 3 * L X := by
    have hsq : (t : ℝ) ≤ (2 * x X) ^ 2 := by nlinarith only [htX, hx3, sq_nonneg (x X - 3)]
    have hl := Real.log_le_log htpos hsq
    rw [Real.log_pow, Nat.cast_ofNat] at hl
    have hlog := Real.log_nonneg (show 1 ≤ 2 * x X by linarith only [hx3])
    dsimp [H, L]
    linarith only [hl, hlog]
  have htH := mul_le_mul_of_nonneg_right htM (zero_le_one.trans hH)
  have hNH := mul_le_mul_of_nonneg_right hNM (zero_le_one.trans hH)
  have hNTH := hNT.trans (show 3 * M ≤ 3 * M * H by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hH (by positivity : 0 ≤ 3 * M))
  change (t : ℝ) * H + (N : ℝ) * H + (N : ℝ) * D / t ≤ 30 * L X * M
  calc
    _ ≤ (10 * M) * H := by linarith only [htH, hNH, hNTH]
    _ ≤ (10 * M) * (3 * L X) := mul_le_mul_of_nonneg_left hHL (by positivity)
    _ = _ := by ring

theorem ps_box_discard_of (hlog : ps_log_budget) (hdiv : ps_divisor_budget)
    (hgeom : ps_interval_geom) : ps_box_discard := by
  obtain ⟨C, hC, hblocks⟩ := ps_multiplier_blocks_of
  intro p
  have hξ : 0 < ξ p := div_pos p.s_pos (by norm_num)
  obtain ⟨Xshort, hXshort, hshort⟩ := hlog 16 (dStar p - u p) 8 (short_margin p)
  obtain ⟨Xlong, hXlong, hlong⟩ := hlog (960 * C) (ξ p / 2) 9 (half_pos hξ)
  obtain ⟨Xbase, hXbase, hbase⟩ := hlog 4 (a p - p.s) 0 (TypeI.shell_exponent_pos p)
  obtain ⟨Xdiv, hXdiv, hdiv'⟩ := hdiv p
  obtain ⟨Xarc, hXarc, harc⟩ := ps_second_arc_of p
  refine ⟨max (max Xshort Xlong) (max Xbase (max Xdiv Xarc)), by omega, ?_⟩
  intro X hX box k _ _ hshell hcase
  have hX3 : 3 ≤ X := by omega
  have hx1 : 1 ≤ x X := by unfold x; exact_mod_cast (show 1 ≤ X by omega)
  have hx0 : 0 < x X := zero_lt_one.trans_le hx1
  have hL : 0 ≤ L X := zero_le_one.trans (TypeI.one_le_L X)
  rcases hcase with hU | ⟨i, hi, hiD⟩
  · have hbudget : 16 * L X ^ 8 ≤ x X ^ (dStar p - u p) := by
      simpa only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16)] using hshort X (by omega)
    calc
      _ ≤ 16 * L X ^ 8 * (box.U : ℝ) := TypeI.short_box_bound box _
      _ ≤ x X ^ (dStar p - u p) * x X ^ u p :=
        mul_le_mul hbudget hU (Nat.cast_nonneg _) (Real.rpow_nonneg hx0.le _)
      _ = V X p := by rw [← Real.rpow_add hx0, sub_add_cancel, V]
  · let D := box.D i
    let N := Y X / D
    let α := α_k X k
    let exponent := max (1 - b p) (1 - (a p - p.s))
    let M := x X ^ exponent
    have hD : 0 < D := TypeI.box_D_pos box i
    have hM : 0 < M := Real.rpow_pos_of_pos hx0 _
    have hsize : 1 ≤ box.j + box.level.val ∧ box.j + box.level.val ≤ 8 := by
      have h := box.level.isLt
      change box.level.val < 4 at h
      change 1 ≤ box.level.val + 1 + box.level.val ∧ box.level.val + 1 + box.level.val ≤ 8
      omega
    have hfactor (n : ℕ) (hn : n ∈ Icc 1 N) :
        ((orderedFactorizations (box.j + box.level.val) n).card : ℝ) ≤ x X ^ (ξ p / 2) := by
      have hny := (mem_Icc.mp hn).2.trans (Nat.div_le_self (Y X) D)
      have h4 : n ≤ 4 * X := by unfold Y at hny; omega
      exact (hdiv' X (by omega) n (mem_Icc.mp hn).1 h4).2 _ hsize.1 hsize.2
    have hB : 4 ≤ B₀ X p := by
      simpa only [B₀, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), pow_zero, mul_one] using
        hbase X (by omega)
    obtain ⟨d', hd', htLower, htUpper, htβ⟩ := harc X (by omega) α (chosenArc X k).val
      ((chosenArc X k).property hX3) hshell
    have ht : 2 ≤ d'.q := by
      have ht' : (2 : ℝ) ≤ d'.q := by linarith only [hB, htLower]
      exact_mod_cast ht'
    obtain ⟨_, _, hcop, _, he⟩ := hd'
    have hphase : α = (d'.num : ℝ) / d'.q + d'.shift + d'.β := by rw [he]; ring
    have hsum : (∑ n ∈ Icc 1 N, geomMajorant D ((n : ℝ) * α)) ≤
        C * ((d'.q : ℝ) * (1 + Real.log d'.q) + (N : ℝ) * (1 + Real.log d'.q) +
          (N : ℝ) * D / d'.q) := by
      rw [hphase]
      exact hblocks d'.q D N d'.num d'.shift d'.β ht hD hcop htβ
    have hterms := multiplier_terms_le p hX3 ht hD hiD (by linarith only [hB]) htLower htUpper
    have hbudget : (960 * C) * L X ^ 9 ≤ x X ^ (ξ p / 2) := by
      simpa only [abs_of_pos (by positivity : 0 < 960 * C)] using hlong X (by omega)
    have hcoef : 0 ≤ 32 * L X ^ 8 * x X ^ (ξ p / 2) := by positivity
    calc
      _ ≤ 32 * L X ^ 8 * x X ^ (ξ p / 2) *
          ∑ n ∈ Icc 1 N, geomMajorant D ((n : ℝ) * α) :=
        TypeI.long_box_bound hgeom box i hi α _ hfactor
      _ ≤ 32 * L X ^ 8 * x X ^ (ξ p / 2) * (C * (30 * L X * M)) :=
        mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left hterms hC.le)) hcoef
      _ = (960 * C * L X ^ 9) * x X ^ (ξ p / 2) * M := by ring
      _ ≤ x X ^ (ξ p / 2) * x X ^ (ξ p / 2) * M :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hbudget (Real.rpow_nonneg hx0.le _)) hM.le
      _ = x X ^ (exponent + ξ p) := by
        dsimp [M]
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
        congr 1
        ring
      _ ≤ V X p := Real.rpow_le_rpow_of_exponent_le hx1 (long_margin p)

end
end Goldbach

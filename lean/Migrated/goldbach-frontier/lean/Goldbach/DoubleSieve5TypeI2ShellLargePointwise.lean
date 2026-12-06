import Goldbach.DoubleSieve5TypeI2ShellMultiplier
import Goldbach.DoubleSieve5TypeI2ShellReapprox
import Goldbach.SieveRangePiecesAuxLevel
import Batteries.Tactic.OpenPrivate

namespace Goldbach.DoubleSieve5TypeI2Shell

open Finset DS5Plan
open scoped Classical

noncomputable section

open SieveRangePieces (mem_sides_bounds one_lt_x one_le_L sum_dyadic)
open private block_bound sides_card_log from Goldbach.SieveRangePiecesAuxLevel

private theorem L_double_le {X : ℕ} (hX : 3 ≤ X) : L (Y X) ≤ 2 * L X := by
  have hcast : (Y X : ℝ) = 2 * x X := by simp [Y, x]
  have hx := one_lt_x hX
  have hL := one_le_L hX
  have hlog : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  change 1 + Real.log (2 * (Y X : ℝ)) ≤ 2 * L X
  rw [hcast, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity)]
  unfold L at hL ⊢
  linarith only [hlog, hL]

/-- Multiplier blocks at the height of a widened chart. -/
theorem wide_multiplier_blocks : ∃ C : ℝ, 0 < C ∧
    ∀ {X D : ℕ} {α : ℝ} {d : ArcData}, 16 ≤ X → 1 ≤ D → D ≤ Y X →
      ArcWide X α d → 16 ≤ B X d →
      (∑ k ∈ J_N D, geomMajorant (Y X / D) ((k : ℝ) * α)) ≤
        C * L X * ((D : ℝ) + x X / B X d) := by
  obtain ⟨C, hC, hblocks⟩ := ps_multiplier_blocks_of
  refine ⟨256 * C, by positivity, ?_⟩
  intro X D α d hX hD hDY hd hB
  have hx := zero_lt_one.trans (one_lt_x (show 3 ≤ X by omega))
  have hB₀ : 0 < B X d := by linarith only [hB]
  have hsmall : 1 ≤ B X d / 2 := by linarith only [hB]
  obtain ⟨d', order, hd', hlow, hhi, hβ⟩ := wide_second_arc hX hd
  have hq : 2 ≤ d'.q := by
    have hq' : (2 : ℝ) ≤ (d'.q : ℝ) := by linarith only [hB, hlow]
    exact_mod_cast hq'
  have hY : 3 ≤ Y X := by unfold Y; omega
  have hL := one_le_L (show 3 ≤ X by omega)
  have he : x (Y X) / (B X d / 2) = 4 * (x X / B X d) := by
    have hcast : x (Y X) = 2 * x X := by simp [Y, x]
    rw [hcast]
    ring
  have hh : (d'.q : ℝ) ≤ 9 * x (Y X) / (B X d / 2) := by
    rw [mul_div_assoc] at hhi
    rw [mul_div_assoc, he]
    linarith only [hhi, div_pos hx hB₀]
  have h := block_bound hY hD hDY hsmall hd' hq (by linarith only [hlow])
    hh hβ hC hblocks
  rw [he] at h
  refine h.trans ?_
  calc
    _ ≤ 32 * C * (2 * L X) * ((D : ℝ) + 4 * (x X / B X d)) := by
      gcongr
      exact L_double_le (by omega)
    _ ≤ 32 * C * (2 * L X) * (4 * ((D : ℝ) + x X / B X d)) := by
      gcongr
      linarith only [Nat.cast_nonneg (α := ℝ) D]
    _ = _ := by ring

private theorem large_left_pointwise {X : ℕ} {a r K U T C : ℝ}
    {b : TwoSmoothBox} {α : ℝ} {d : ArcData}
    (hX : 3 ≤ X) (hK : 1 ≤ K) (hb : FixedBox X b K)
    (hlarge : x X ^ ((1 - a) / 2 + r) < b.left) (hB : 0 < B X d)
    (hU : 0 ≤ U) (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hcoeff : ∀ n ∈ dyad X b.short, ‖b.c n‖ ≤ U)
    (hdiv : ∀ j ∈ Icc 1 (Y X), (j.divisors.card : ℝ) ≤ T)
    (hblocks : ∀ D ∈ srSides X,
      (∑ k ∈ J_N D, geomMajorant (Y X / D) ((k : ℝ) * α)) ≤
        C * L X * ((D : ℝ) + x X / B X d)) :
    ‖boxSum X b α‖ ≤ (16 * C * K * U * T * L X ^ 4) *
      (x X ^ ((1 + a) / 2 - r) + x X / B X d) := by
  let V := x X ^ ((1 + a) / 2 - r)
  let W := x X / B X d
  let F (k : ℕ) := longMultiplier X b k α
  have hx := zero_lt_one.trans (one_lt_x hX)
  have hL := one_le_L hX
  have hVW : 0 ≤ V + W := by dsimp [V, W]; positivity
  have hU' : 0 ≤ 2 * U * T * L X ^ 2 := by positivity
  have hbyD (D : ℕ) (hD : D ∈ srSides X) :
      ‖∑ k ∈ J_N D, F k‖ ≤ (8 * C * K * U * T * L X ^ 3) * (V + W) := by
    by_cases hd : (D : ℝ) ≤ 4 * K * V
    · have hs : (D : ℝ) + W ≤ 4 * K * (V + W) := by
        have hW : 0 ≤ W := by dsimp [W]; positivity
        have h := le_mul_of_one_le_left hW (show 1 ≤ 4 * K by linarith only [hK])
        nlinarith only [hd, h]
      calc
        _ ≤ ∑ k ∈ J_N D, (2 * U * T * L X ^ 2) * geomMajorant (Y X / D) ((k : ℝ) * α) :=
          norm_sum_le_of_le _ fun k hk =>
            longMultiplier_bound hX hb (mem_sides_bounds hD).1 (Finset.mem_Ico.mp hk).1
              hU hT hcoeff hdiv α
        _ ≤ (2 * U * T * L X ^ 2) * (C * L X * ((D : ℝ) + W)) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hblocks D hD) hU'
        _ ≤ (2 * U * T * L X ^ 2) * (C * L X * (4 * K * (V + W))) := by
          gcongr
        _ = _ := by ring
    · have hs : ∑ k ∈ J_N D, F k = 0 := Finset.sum_eq_zero fun k hk =>
        longMultiplier_large_cutoff hX hb hlarge
          ((lt_of_not_ge hd).trans_le (Nat.cast_le.mpr (Finset.mem_Ico.mp hk).1)) α
      rw [hs, norm_zero]
      positivity
  rw [boxSum_eq_sum_longMultiplier X b α,
    sum_dyadic X F (fun _ hk => longMultiplier_outside hk)]
  calc
    _ ≤ ∑ D ∈ srSides X, (8 * C * K * U * T * L X ^ 3) * (V + W) :=
      norm_sum_le_of_le _ hbyD
    _ = ((srSides X).card : ℝ) * ((8 * C * K * U * T * L X ^ 3) * (V + W)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * L X) * ((8 * C * K * U * T * L X ^ 3) * (V + W)) :=
      mul_le_mul_of_nonneg_right (sides_card_log hX) (by positivity)
    _ = _ := by unfold V W; ring

/-- Pointwise estimate in the large-side case, uniform in all wide high charts. -/
theorem eventually_large_side_pointwise {a ρ r K ε : ℝ} {family : ℕ → Set TwoSmoothBox}
    (hρ : 0 < ρ) (hK : 1 ≤ K) (hε : 0 < ε) (hf : HasMaskedTwists family) :
    sr2Eventually fun X => ∀ (b : TwoSmoothBox) (α : ℝ) (d : ArcData),
      b ∈ family X → FixedBox X b K →
      x X ^ ((1 - a) / 2 + r) < max b.left b.right →
      ArcWide X α d → x X ^ ρ ≤ B X d →
      ‖boxSum X b α‖ ≤ x X ^ ε * (x X ^ ((1 + a) / 2 - r) + x X / B X d) := by
  obtain ⟨Cb, hCb, hb⟩ := wide_multiplier_blocks
  obtain ⟨Cc, hCc, hc⟩ := hf (ε / 3) (by positivity)
  obtain ⟨Xd, _, hd⟩ := sr_divisor_budget_of (ε / 3) (by positivity)
  obtain ⟨Xb, _, hxb⟩ := ps_log_budget_of 16 ρ 0 hρ
  obtain ⟨Xl, _, hl⟩ := ps_log_budget_of (16 * Cb * K * Cc) (ε / 3) 4 (by positivity)
  refine ⟨max 16 (max Xd (max Xb Xl)), by omega, ?_⟩
  intro X hX b α d hfamily hbox hlarge hArc hHeight
  have hX₀ : 16 ≤ X := by omega
  have hX₃ : 3 ≤ X := by omega
  have hx := zero_lt_one.trans (one_lt_x hX₃)
  have hB : 16 ≤ B X d := (by simpa using hxb X (by omega) : (16 : ℝ) ≤ x X ^ ρ).trans hHeight
  have hB₀ : 0 < B X d := by linarith only [hB]
  let E := x X ^ (ε / 3)
  have hE : 0 < E := Real.rpow_pos_of_pos hx _
  have hdiv (k : ℕ) (hk : k ∈ Icc 1 (Y X)) : (k.divisors.card : ℝ) ≤ E :=
    hd X (by omega) k (Finset.mem_Icc.mp hk).1 (by unfold Y at hk; have := (Finset.mem_Icc.mp hk).2; omega)
  have hc' := (hc X b hX₃ hfamily).1
  have hblk (D : ℕ) (hD : D ∈ srSides X) :=
    hb hX₀ (mem_sides_bounds hD).1 (mem_sides_bounds hD).2 hArc hB
  have hL : 16 * Cb * K * Cc * L X ^ 4 ≤ E := by
    have hpos : 0 ≤ 16 * Cb * K * Cc := by positivity
    simpa only [abs_of_nonneg hpos] using hl X (by omega)
  have he : 16 * Cb * K * (Cc * E) * E * L X ^ 4 ≤ x X ^ ε := calc
    _ = (16 * Cb * K * Cc * L X ^ 4) * E * E := by ring
    _ ≤ E * E * E :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL hE.le) hE.le
    _ = _ := by
      dsimp [E]
      rw [← Real.rpow_add hx, ← Real.rpow_add hx]
      congr 1
      ring
  suffices H : ‖boxSum X b α‖ ≤ (16 * Cb * K * (Cc * E) * E * L X ^ 4) *
      (x X ^ ((1 + a) / 2 - r) + x X / B X d) from
    H.trans (mul_le_mul_of_nonneg_right he (by positivity))
  rcases lt_max_iff.mp hlarge with hleft | hright
  · exact large_left_pointwise hX₃ hK hbox hleft hB₀ (by positivity) hE.le hCb.le hc' hdiv hblk
  · rw [← boxSum_swapSmoothSides X b α]
    exact large_left_pointwise hX₃ hK (fixedBox_swapSmoothSides hbox) hright hB₀
      (by positivity) hE.le hCb.le hc' hdiv hblk

end

end Goldbach.DoubleSieve5TypeI2Shell

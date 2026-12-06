import Goldbach.SieveRange4GapAuxModel
import Batteries.Tactic.OpenPrivate

/-! Stage 4 (θ = 1/7), module G: prime-side square mass on the two discarded parts of the target
spectrum. The statements hold for any stage-1 prime side and any target exponent with the
displayed numerical margins. The margins are re-checked for `1/7 < a`: with `ν/2 = 1/60` and
`ε ≤ 1/60000`, `2ε + ν/2 + 1/100 ≤ 0.027 < 1/7`, `3ε + 1/100 ≤ 0.0101 < 1/60 = ν/2`. -/

namespace Goldbach.SieveRange4Gap

open Finset
open PowerSavingShell (one_le_x one_le_L)
open SieveRangeShell (denom_le_level grid_pos)
open scoped Classical

noncomputable section

open private avg_le rpow_ratio_le from Goldbach.SieveRangeShell

/-- The three exponent margins used on the stage-4 prime side. -/
lemma low_margin (p : SRParams4) :
    2 * srEps p.primeSide + srNu p.primeSide / 2 + 1 / 100 ≤ p.a := by
  have hgap : (1 / 7 : ℝ) < p.a := p.gap
  rw [nu_eq p]
  linarith only [eps_le p, hgap]

lemma small_margin (p : SRParams4) : 3 * srEps p.primeSide + 1 / 100 ≤ srNu p.primeSide / 2 := by
  rw [nu_eq p]
  linarith only [eps_le p]

lemma target_margin (p : SRParams4) : 3 * srEps p.primeSide + 1 / 100 ≤ p.a := by
  have hgap : (1 / 7 : ℝ) < p.a := p.gap
  linarith only [eps_le p, hgap]

lemma low_arc_mean_le {X : ℕ} {ps : SRParams} {a : ℝ} {A : Finset ℕ} (hX : 3 ≤ X)
    (hexp : 2 * srEps ps + srNu ps / 2 + 1 / 100 ≤ a)
    (hCard : x X ^ a ≤ m A)
    (hCount : ((srSpec X A).card : ℝ) / P X ≤ 1 / (srEta X ^ 2 * m A))
    (hLow : ∀ (α : ℝ) (d : ArcData), Arc (Q X) α d → d.q ≤ srR₀ X ps →
      ‖srF₀ X ps α‖ ≤ x X ^ srEps ps * Real.sqrt (x X * B X d)) :
    gridMean (P X) ((srSpec X A).filter fun k => ¬ srBmin X ps ≤ B_k X k) (srF₀ X ps) ≤
      x X * L X ^ 10 / x X ^ (1 / 100 : ℝ) := by
  have hX1 : 1 ≤ X := by omega
  have hx1 := one_le_x hX1
  have hx := zero_lt_one.trans_le hx1
  have hL : 0 < L X := zero_lt_one.trans_le (one_le_L hX1)
  have hm : 0 < m A := (Real.rpow_pos_of_pos hx _).trans_le hCard
  let low := (srSpec X A).filter fun k => ¬ srBmin X ps ≤ B_k X k
  have hν : srNu ps / 2 ≤ srNu ps := by linarith only [SieveRangeGap.nu_pos ps]
  have hPoint : ∀ k ∈ low, ‖srF₀ X ps (α_k X k)‖ ^ 2 ≤
      x X * x X ^ (2 * srEps ps + srNu ps / 2) := by
    intro k hk
    let d := (chosenArc X k).val
    have hd : Arc (Q X) (α_k X k) d := (chosenArc X k).property hX
    have hB : B X d ≤ srBmin X ps := (lt_of_not_ge (mem_filter.mp hk).2).le
    have hq : d.q ≤ srR₀ X ps := by
      apply (Nat.le_floor_iff (Real.rpow_nonneg hx.le _)).mpr
      exact (denom_le_level X d).trans (hB.trans (Real.rpow_le_rpow_of_exponent_le hx1 hν))
    calc
      _ ≤ (x X ^ srEps ps * Real.sqrt (x X * srBmin X ps)) ^ 2 := by
        apply pow_le_pow_left₀ (norm_nonneg _)
        exact (hLow _ d hd hq).trans (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hB hx.le)) (Real.rpow_nonneg hx.le _))
      _ = _ := by
        rw [mul_pow, Real.sq_sqrt (by unfold srBmin; positivity), srBmin,
          ← Real.rpow_mul_natCast hx.le, Real.rpow_add hx]
        push_cast
        ring_nf
  have hLowCard : (low.card : ℝ) / P X ≤ 1 / (srEta X ^ 2 * m A) :=
    (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) (grid_pos X).le).trans hCount
  have hRatio : x X ^ (2 * srEps ps + srNu ps / 2) / m A ≤ 1 / x X ^ (1 / 100 : ℝ) :=
    rpow_ratio_le hX1 hexp hCard
  calc
    _ ≤ (low.card : ℝ) / P X * (x X * x X ^ (2 * srEps ps + srNu ps / 2)) :=
      GeneralTargets.gridMean_le_card_mul hPoint
    _ ≤ (1 / (srEta X ^ 2 * m A)) * (x X * x X ^ (2 * srEps ps + srNu ps / 2)) :=
      mul_le_mul_of_nonneg_right hLowCard (by positivity)
    _ = (x X * L X ^ 10) * (x X ^ (2 * srEps ps + srNu ps / 2) / m A) := by
      rw [srEta]
      field_simp [hL.ne', hm.ne']
    _ ≤ (x X * L X ^ 10) * (1 / x X ^ (1 / 100 : ℝ)) :=
      mul_le_mul_of_nonneg_left hRatio (by positivity)
    _ = _ := mul_one_div _ _

lemma small_envelope_mean_le {X : ℕ} {ps : SRParams} {a : ℝ} {A : Finset ℕ} (hX : 1 ≤ X)
    (hB : 3 * srEps ps + 1 / 100 ≤ srNu ps / 2) (ha : 3 * srEps ps + 1 / 100 ≤ a)
    (hCard : x X ^ a ≤ m A)
    (hEnergy : srAvg X (srUpper X A (srBmin X ps)) (fun k => (x X / B_k X k) ^ 2) ≤
      x X ^ (1 + srEps ps) / srEta X ^ 2 * (1 / srBmin X ps + 1 / m A)) :
    gridMean (P X) ((srUpper X A (srBmin X ps)).filter
      fun k => ¬ 2 * srEnvelope X ps k < ‖srF₀ X ps (α_k X k)‖) (srF₀ X ps) ≤
      8 * x X * L X ^ 10 / x X ^ (1 / 100 : ℝ) := by
  have hx := zero_lt_one.trans_le (one_le_x hX)
  have hL : 0 < L X := zero_lt_one.trans_le (one_le_L hX)
  have hBmin : 0 < srBmin X ps := Real.rpow_pos_of_pos hx _
  have hm := (Real.rpow_pos_of_pos hx _).trans_le hCard
  let small := (srUpper X A (srBmin X ps)).filter
    fun k => ¬ 2 * srEnvelope X ps k < ‖srF₀ X ps (α_k X k)‖
  let scale := 4 * (x X ^ srEps ps) ^ 2
  have hPoint : ∀ k ∈ small, ‖srF₀ X ps (α_k X k)‖ ^ 2 ≤ scale * (x X / B_k X k) ^ 2 := by
    intro k hk
    have h := pow_le_pow_left₀ (norm_nonneg _)
      (le_of_not_gt (mem_filter.mp hk).2) 2
    exact h.trans_eq (by unfold srEnvelope scale; ring)
  have hSw : x X ^ (3 * srEps ps) / srBmin X ps ≤ 1 / x X ^ (1 / 100 : ℝ) :=
    rpow_ratio_le hX (v := srNu ps / 2) hB (le_refl _)
  have hAw : x X ^ (3 * srEps ps) / m A ≤ 1 / x X ^ (1 / 100 : ℝ) :=
    rpow_ratio_le hX ha hCard
  calc
    _ ≤ srAvg X small (fun k => scale * (x X / B_k X k) ^ 2) := avg_le hPoint
    _ ≤ scale * srAvg X (srUpper X A (srBmin X ps)) (fun k => (x X / B_k X k) ^ 2) := by
      unfold srAvg
      rw [← mul_div_assoc, mul_sum]
      exact div_le_div_of_nonneg_right
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity))
        (grid_pos X).le
    _ ≤ scale * (x X ^ (1 + srEps ps) / srEta X ^ 2 * (1 / srBmin X ps + 1 / m A)) :=
      mul_le_mul_of_nonneg_left hEnergy (by dsimp only [scale]; positivity)
    _ = (4 * x X * L X ^ 10) *
        (x X ^ (3 * srEps ps) / srBmin X ps + x X ^ (3 * srEps ps) / m A) := by
      have hscale : scale * x X ^ (1 + srEps ps) = 4 * x X * x X ^ (3 * srEps ps) := by
        dsimp only [scale]
        rw [← Real.rpow_mul_natCast hx.le, Real.rpow_add hx 1, Real.rpow_one]
        push_cast
        rw [show 4 * x X ^ (srEps ps * 2) * (x X * x X ^ srEps ps) =
          4 * x X * (x X ^ (srEps ps * 2) * x X ^ srEps ps) by ring,
          ← Real.rpow_add hx, show srEps ps * 2 + srEps ps = 3 * srEps ps by ring]
      rw [← mul_assoc, ← mul_div_assoc, hscale, srEta]
      field_simp [hL.ne', hBmin.ne', hm.ne']
    _ ≤ (4 * x X * L X ^ 10) * (1 / x X ^ (1 / 100 : ℝ) + 1 / x X ^ (1 / 100 : ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add hSw hAw) (by positivity)
    _ = _ := by ring

end
end Goldbach.SieveRange4Gap

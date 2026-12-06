import Goldbach.SieveRangeLevelsAuxCount

/-! The level bounds and reapproximation for the signed sieve on the Goldbach grid. -/

namespace Goldbach

open Finset
open scoped Classical

noncomputable section

namespace SieveRangeLevels

private def levelIndices (X : ℕ) : Finset (ℕ × ℕ) :=
  range (dyadicLevels (Y X)) ×ˢ range (dyadicLevels (Y X))

private def levelIndex (X k : ℕ) : ℕ × ℕ :=
  (Nat.log 2 (chosenArc X k).val.q, Nat.log 2 ⌊B_k X k⌋₊)

private lemma level_index_mem {X k : ℕ} {A : Finset ℕ} (hX : 3 ≤ X) (hk : k ∈ srSpec X A) :
    levelIndex X k ∈ levelIndices X ∧ k ∈ srLevel X A (levelIndex X k).1 (levelIndex X k).2 := by
  let d := (chosenArc X k).val
  let h := ⌊B_k X k⌋₊
  have hd : Arc (Q X) (α_k X k) d := (chosenArc X k).property hX
  have hx : 1 ≤ x X := Nat.one_le_cast.mpr (by omega)
  have hy : Y X ≠ 0 := by unfold Y; omega
  have hB1 : 1 ≤ B_k X k := (arc_height hd).1
  have hBY : B_k X k ≤ (Y X : ℝ) := by
    have hycast : (Y X : ℝ) = 2 * x X := by simp [Y, x]
    rw [hycast]
    exact (arc_height hd).2.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.mpr (Or.inr hx)) (by norm_num))
  have hfloor : (h : ℝ) ≤ B_k X k := Nat.floor_le (zero_le_one.trans hB1)
  have hqY : d.q ≤ Y X := Nat.cast_le.mp ((q_le_height (zero_le_one.trans hx) d).trans hBY)
  have hhY : h ≤ Y X := Nat.cast_le.mp (hfloor.trans hBY)
  constructor
  · simp only [levelIndex, levelIndices, dyadicLevels, if_neg hy, mem_product, mem_range]
    exact ⟨Nat.lt_succ_of_le (Nat.log_mono_right hqY), Nat.lt_succ_of_le (Nat.log_mono_right hhY)⟩
  · refine mem_filter.mpr ⟨hk, ?_, ?_, ?_⟩
    · change d.q ∈ Ico (2 ^ Nat.log 2 d.q) (2 * 2 ^ Nat.log 2 d.q)
      refine mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (Nat.ne_of_gt hd.1), ?_⟩
      rw [← pow_succ']
      exact Nat.lt_pow_succ_log_self (by decide) _
    · have hh : 0 < h := Nat.floor_pos.mpr hB1
      have hlo : (2 : ℝ) ^ Nat.log 2 h ≤ (h : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hh.ne'
      exact hlo.trans hfloor
    · have hup : h + 1 ≤ 2 ^ (Nat.log 2 h + 1) := Nat.lt_pow_succ_log_self (by decide) h
      have hup' : (h : ℝ) + 1 ≤ (2 : ℝ) ^ (Nat.log 2 h + 1) := by exact_mod_cast hup
      exact (Nat.lt_floor_add_one _).trans_le hup'

private lemma level_indices_card_le {X : ℕ} (hx : 1 ≤ x X) :
    ((levelIndices X).card : ℝ) ≤ 4 * L X ^ 2 := by
  have hy : Y X ≠ 0 := by
    have hx' : 1 ≤ X := Nat.one_le_cast.mp hx
    unfold Y
    omega
  have hlog0 := Real.log_nonneg (show 1 ≤ 2 * x X by linarith only [hx])
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlog : (Nat.log 2 (Y X) : ℝ) ≤ 2 * Real.log (2 * x X) := by
    refine (Real.natLog_le_logb (Y X) 2).trans ?_
    simp only [Real.logb, Y, Nat.cast_mul, Nat.cast_ofNat]
    change Real.log (2 * x X) / Real.log 2 ≤ 2 * Real.log (2 * x X)
    rw [div_le_iff₀ (by linarith only [hlog2])]
    nlinarith only [mul_nonneg hlog0 (show 0 ≤ Real.log 2 - 1 / 2 by linarith only [hlog2])]
  have hlevels : (dyadicLevels (Y X) : ℝ) ≤ 2 * L X := by
    rw [dyadicLevels, if_neg hy, Nat.cast_add, Nat.cast_one, L]
    linarith only [hlog]
  rw [levelIndices, card_product, card_range, Nat.cast_mul, ← sq]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hlevels 2).trans_eq (by ring)

private lemma restricted_level_energy {X i j : ℕ} {A E : Finset ℕ} {cut δ : ℝ}
    (hx : 0 < x X) (hm : 0 < m A) (hcut : 1 ≤ cut)
    (hE : E ⊆ srLevel X A i j) (hBcut : ∀ k ∈ E, cut ≤ B_k X k)
    (hcount : ((srLevel X A i j).card : ℝ) / P X ≤
      x X ^ δ / srEta X ^ 2 * ((2 : ℝ) ^ j / x X) * (1 + (2 : ℝ) ^ i / m A)) :
    srAvg X E (fun k => (x X / B_k X k) ^ 2) ≤
      2 * (x X ^ (1 + δ) / srEta X ^ 2) * (1 / cut + 1 / m A) := by
  let B' := (2 : ℝ) ^ j
  let Q' := (2 : ℝ) ^ i
  have hB : 0 < B' := pow_pos (by norm_num) _
  have hcut0 : 0 < cut := zero_lt_one.trans_le hcut
  by_cases hne : E.Nonempty
  · obtain ⟨k, hk⟩ := hne
    have hlevel := (mem_filter.mp (hE hk)).2
    have hBhigh : B_k X k < 2 * B' := by simpa only [B', pow_succ'] using hlevel.2.2
    have hcutB : cut ≤ 2 * B' := (hBcut k hk).trans hBhigh.le
    have hQB : Q' ≤ 2 * B' := by
      have hQq : Q' ≤ ((chosenArc X k).val.q : ℝ) := by
        dsimp [Q']
        exact_mod_cast (mem_Ico.mp hlevel.1).1
      exact (hQq.trans (q_le_height hx.le (chosenArc X k).val)).trans hBhigh.le
    have hBinv : 1 / B' ≤ 2 / cut := (div_le_div_iff₀ hB hcut0).mpr (by simpa using hcutB)
    have hQratio : Q' / B' ≤ 2 := (div_le_iff₀ hB).mpr hQB
    have hterm (k : ℕ) (hk : k ∈ E) : (x X / B_k X k) ^ 2 ≤ (x X / B') ^ 2 := by
      have hBk : B' ≤ B_k X k := (mem_filter.mp (hE hk)).2.2.1
      exact pow_le_pow_left₀ (div_nonneg hx.le (hB.le.trans hBk))
        (div_le_div_of_nonneg_left hx.le hB hBk) 2
    have hP := P_pos X
    calc
      _ ≤ (∑ _k ∈ E, (x X / B') ^ 2) / (P X : ℝ) :=
        div_le_div_of_nonneg_right (sum_le_sum hterm) hP.le
      _ = (E.card : ℝ) / P X * (x X / B') ^ 2 := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ((srLevel X A i j).card : ℝ) / P X * (x X / B') ^ 2 := by
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hE)) hP.le) (sq_nonneg _)
      _ ≤ (x X ^ δ / srEta X ^ 2 * (B' / x X) * (1 + Q' / m A)) * (x X / B') ^ 2 :=
        mul_le_mul_of_nonneg_right hcount (sq_nonneg _)
      _ = x X ^ (1 + δ) / srEta X ^ 2 * (1 / B' + (Q' / B') / m A) := by
        rw [Real.rpow_add hx, Real.rpow_one]
        field_simp
      _ ≤ x X ^ (1 + δ) / srEta X ^ 2 * (2 / cut + 2 / m A) :=
        mul_le_mul_of_nonneg_left (add_le_add hBinv (div_le_div_of_nonneg_right hQratio hm.le))
          (by positivity)
      _ = _ := by ring
  · rw [srAvg, not_nonempty_iff_eq_empty.mp hne, sum_empty, zero_div]
    positivity

end SieveRangeLevels

open SieveRangeLevels

theorem sr_level_energy_of : sr_level_energy := by
  intro δ hδ
  obtain ⟨Xc, hXc, hcount⟩ := sr_level_count_of (δ / 2) (by positivity)
  obtain ⟨Xl, _, hlog⟩ := ps_log_budget_of 8 (δ / 2) 2 (by positivity)
  refine ⟨max Xc Xl, hXc.trans (le_max_left _ _), ?_⟩
  intro X hX A hA hsub cut hcut
  have hXcount := (le_max_left Xc Xl).trans hX
  have hX3 := hXc.trans hXcount
  have hx : 1 ≤ x X := Nat.one_le_cast.mpr (by omega)
  have hx0 : 0 < x X := zero_lt_one.trans_le hx
  have hm : 0 < m A := Nat.cast_pos.mpr (card_pos.mpr hA)
  have hcut0 : 0 < cut := zero_lt_one.trans_le hcut
  let E := srUpper X A cut
  let energy (k : ℕ) := (x X / B_k X k) ^ 2
  let block (ij : ℕ × ℕ) := E.filter fun k => levelIndex X k = ij
  let blockBound := 2 * (x X ^ (1 + δ / 2) / srEta X ^ 2) * (1 / cut + 1 / m A)
  have hmaps (k : ℕ) (hk : k ∈ E) : levelIndex X k ∈ levelIndices X :=
    (level_index_mem hX3 (mem_filter.mp hk).1).1
  have hblock (ij : ℕ × ℕ) : srAvg X (block ij) energy ≤ blockBound := by
    apply restricted_level_energy hx0 hm hcut ?_ ?_ (hcount X hXcount A hA hsub ij.1 ij.2)
    · intro k hk
      have ⟨hkE, hidx⟩ := mem_filter.mp hk
      have hlevel := (level_index_mem hX3 (mem_filter.mp hkE).1).2
      rwa [hidx] at hlevel
    · exact fun k hk => (mem_filter.mp (mem_filter.mp hk).1).2
  have hbudget : 8 * L X ^ 2 * x X ^ (1 + δ / 2) ≤ x X ^ (1 + δ) := calc
    _ ≤ x X ^ (δ / 2) * x X ^ (1 + δ / 2) := by
      exact mul_le_mul_of_nonneg_right (by simpa using hlog X ((le_max_right Xc Xl).trans hX)) (by positivity)
    _ = _ := by rw [← Real.rpow_add hx0]; congr 1; ring
  calc
    _ = ∑ ij ∈ levelIndices X, srAvg X (block ij) energy := by
      simp only [srAvg, ← sum_div, E, block]
      rw [sum_fiberwise_of_maps_to hmaps]
    _ ≤ ∑ _ij ∈ levelIndices X, blockBound := sum_le_sum fun ij _ => hblock ij
    _ = ((levelIndices X).card : ℝ) * blockBound := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (4 * L X ^ 2) * blockBound :=
      mul_le_mul_of_nonneg_right (level_indices_card_le hx) (by dsimp [blockBound]; positivity)
    _ = (8 * L X ^ 2 * x X ^ (1 + δ / 2)) / srEta X ^ 2 * (1 / cut + 1 / m A) := by
      dsimp [blockBound]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hbudget (sq_nonneg _)) (by positivity)

end
end Goldbach

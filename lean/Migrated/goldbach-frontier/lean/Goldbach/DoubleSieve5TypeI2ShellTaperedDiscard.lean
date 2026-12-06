import Goldbach.DoubleSieve5TypeI2ShellTaperedSplit
import Goldbach.DoubleSieve5TypeI2ShellDiscard
import Goldbach.DoubleSieve5TypeI2ShellMixEnergy
import Batteries.Tactic.OpenPrivate

namespace Goldbach.DoubleSieve5TypeI2Shell

open Finset MeasureTheory DS5Plan
open scoped Classical

noncomputable section

open private continuous_maskedBox from Goldbach.DoubleSieve5TypeI2ShellRefinement

def taperedLowerUnit (X : ℕ) (b : TwoSmoothBox) (E : BoxEndpoints) (δ r : ℝ)
    (q : ℕ) [NeZero q] (a : (ZMod q)ˣ) (β : ℝ) : ℂ :=
  if (q : ℝ) ≤ x X ^ (1 / 2 - r) then project (chart (taperedBox X b E δ) β) a else 0

def taperedDiscardedUnit (X : ℕ) (b : TwoSmoothBox) (E : BoxEndpoints) (δ r : ℝ)
    (q : ℕ) [NeZero q] (a : (ZMod q)ˣ) (β : ℝ) : ℂ :=
  if x X ^ (1 / 2 - r) < (q : ℝ) then project (chart (taperedLarge X b E δ r q) β) a else 0

def taperedLower (X : ℕ) (b : TwoSmoothBox) (E : BoxEndpoints) (δ r : ℝ) : ℕ → ℕ → ℝ → ℂ :=
  onNumerator (taperedLowerUnit X b E δ r)

def taperedDiscarded (X : ℕ) (b : TwoSmoothBox) (E : BoxEndpoints) (δ r : ℝ) : ℕ → ℕ → ℝ → ℂ :=
  onNumerator (taperedDiscardedUnit X b E δ r)

theorem continuous_taperedLower (X : ℕ) (b : TwoSmoothBox) (E : BoxEndpoints) (δ r : ℝ)
    (q a : ℕ) : Continuous (taperedLower X b E δ r q a) := by
  apply continuous_onNumerator
  intro q _ u
  by_cases hq : (q : ℝ) ≤ x X ^ (1 / 2 - r)
  · have h : taperedLowerUnit X b E δ r q u = fun β => project (chart (taperedBox X b E δ) β) u :=
      funext fun β => if_pos hq
    rw [h]
    exact continuous_project_chart (continuous_cutWeightedBox X b _ _) u
  · have h : taperedLowerUnit X b E δ r q u = fun _ => 0 := funext fun β => if_neg hq
    rw [h]
    exact continuous_const

theorem continuous_taperedDiscarded (X : ℕ) (b : TwoSmoothBox) (E : BoxEndpoints) (δ r : ℝ)
    (q a : ℕ) : Continuous (taperedDiscarded X b E δ r q a) := by
  apply continuous_onNumerator
  intro q _ u
  by_cases hq : x X ^ (1 / 2 - r) < (q : ℝ)
  · have h : taperedDiscardedUnit X b E δ r q u =
        fun β => project (chart (taperedLarge X b E δ r q) β) u :=
      funext fun β => if_pos hq
    rw [h]
    exact continuous_project_chart (continuous_finsetSum _ fun i _ =>
      continuous_const.mul (continuous_cutWeightedBox X b _ _)) u
  · have h : taperedDiscardedUnit X b E δ r q u = fun _ => 0 := funext fun β => if_neg hq
    rw [h]
    exact continuous_const

private theorem boxSum_masked_ones (X : ℕ) (b : TwoSmoothBox) :
    maskedBox X b (1, 1, 1) (1, 1, 1) = boxSum X b := by
  have he : (fun n u v : ℕ => 1 ∣ n ∧ 1 ∣ u ∧ 1 ∣ v ∧
      (n / 1).Coprime 1 ∧ (u / 1).Coprime 1 ∧ (v / 1).Coprime 1) = fun _ _ _ => True := by
    funext n u v
    exact propext ⟨fun _ => trivial, fun _ => ⟨one_dvd _, one_dvd _, one_dvd _,
      Nat.coprime_one_right _, Nat.coprime_one_right _, Nat.coprime_one_right _⟩⟩
  unfold maskedBox boxSum
  rw [he]

set_option maxHeartbeats 750000 in
/-- Both discarded ranges keep their X^(1-r) costs after smoothing,
before the retained moment is used. -/
theorem tapered_discard_energy (H : DirichletLZerosOnLine) {K ε r : ℝ} {family : ℕ → Set TwoSmoothBox}
    (hK : 1 ≤ K) (hε : 0 < ε) (hf : HasMaskedTwists family) :
    ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X =>
      ∀ (b : TwoSmoothBox) (E : BoxEndpoints) (δ R : ℝ) (U : wideCentres X → Set ℝ),
        b ∈ family X → FixedBox X b K → 0 ≤ δ → (∀ i, U i ⊆ wideCell X R i.val) →
        (∑ i : wideCentres X, ∫ α in U i,
          ‖taperedLower X b E δ r i.val.1 i.val.2.1 (α - centre i.val)‖ ^ 2) ≤ C * x X ^ ε * x X ^ (1 - r) ∧
        (∑ i : wideCentres X, ∫ α in U i,
          ‖taperedDiscarded X b E δ r i.val.1 i.val.2.1 (α - centre i.val)‖ ^ 2) ≤ C * x X ^ ε * x X ^ (1 - r) := by
  obtain ⟨C, hC, X₁, _, h₁⟩ := projected_weighted_masks_le H hK (show 0 < ε / 2 by positivity)
    (hasMaskedTwists_shortClosure hf)
  obtain ⟨X₂, _, h₂⟩ := sr_divisor_budget_of (ε / 20) (by positivity)
  refine ⟨3 * C, by positivity, max 3 (max X₁ X₂), by omega, ?_⟩
  intro X hX b E δ R U hfamily hb hδ hc
  have hx := SieveRangePieces.one_lt_x (show 3 ≤ X by omega)
  have hx₀ := zero_lt_one.trans hx
  let w := cutMixWeight X (boxTaperFactors X b E δ)
  have hw (k : CutKeys X) : 0 ≤ w k :=
    cutMixWeight_nonneg (boxTaperFactors_monotone hδ (zero_le_one.trans hb.2.1) (zero_le_one.trans hb.2.2.1))
      (fun j => (boxTaperFactors_mem_Icc X b E δ j 0).1) k
  have hsum : (∑ k : CutKeys X, w k) ≤ 1 :=
    sum_cutMixWeight_le (fun j => boxTaperFactors_mem_Icc X b E δ j (Y X))
  have hk (k : CutKeys X) : clippedBox X b k ∈ shortClosure family X := ⟨b, hfamily, rfl, rfl⟩
  let R₀ := C * x X ^ ε
  have hR₀ : 0 ≤ R₀ := by dsimp [R₀]; positivity
  have eHalf : x X ^ (ε / 2) * x X ^ (ε / 2) = x X ^ ε := by
    rw [← Real.rpow_add hx₀]
    congr 1
    ring
  have hLow (q : ℕ) [NeZero q] (hq : q ≤ Q X) :
      (∫ β in wideOffset X q, ∑ a : (ZMod q)ˣ,
        ‖project (chart (taperedBox X b E δ) β) a‖ ^ 2) ≤ R₀ * Real.sqrt (x X) := by
    have he : taperedBox X b E δ = fun α => ∑ k : CutKeys X, (w k : ℂ) * boxSum X (clippedBox X b k) α :=
      funext fun α => cutWeightedBox_eq_mix X b _ _ α
    rw [he]
    refine projected_mix_energy_le (q := q) univ w (fun k => boxSum X (clippedBox X b k))
      (fun k _ => hw k) hsum (fun k _ => continuous_boxSum X _) (by positivity) fun k _ => ?_
    let d : DivisorTriple := (1, 1, 1)
    have hd : d ∈ divisorTriples q := mem_divisorTriples.mpr ⟨one_dvd q, one_dvd q, one_dvd q⟩
    have h := h₁ X (by omega) (clippedBox X b k) q (hk k) (fixedBox_clipped hb k) hq
      ({()} : Finset Unit) (fun _ => d) (fun _ => d) (fun _ => (1 : ℂ)) 1 (by norm_num)
      (fun _ _ => ⟨by simp, by norm_num [d, tripleProduct], hd, hd⟩)
    have h' : (∫ β in wideOffset X q, ∑ a : (ZMod q)ˣ,
        ‖project (chart (boxSum X (clippedBox X b k)) β) a‖ ^ 2) ≤
        C * Real.sqrt (x X) * x X ^ (ε / 2) := by
      simpa only [Finset.sum_singleton, one_mul, mul_one, boxSum_masked_ones, d, Finset.card_singleton,
        Nat.cast_one, one_pow, div_one] using h
    refine h'.trans ?_
    have hp := Real.rpow_le_rpow_of_exponent_le hx.le (show ε / 2 ≤ ε by linarith)
    unfold R₀
    calc
      _ ≤ C * Real.sqrt (x X) * x X ^ ε := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by ring
  have hLarge (q : ℕ) [NeZero q] (hq : q ≤ Q X) :
      (∫ β in wideOffset X q, ∑ a : (ZMod q)ˣ,
        ‖project (chart (taperedLarge X b E δ r q) β) a‖ ^ 2) ≤
        R₀ * (Real.sqrt (x X) / x X ^ r) := by
    let I := largeDivisorTuples X q r
    let f (k : CutKeys X) (α : ℝ) :=
      ∑ i ∈ I, shellMobius i * maskedBox X (clippedBox X b k) (shellMultiples i) (shellShortMask q i) α
    have he : taperedLarge X b E δ r q = fun α => ∑ k : CutKeys X, (w k : ℂ) * f k α :=
      funext (taperedLarge_eq_mix X b E δ r q)
    rw [he]
    have hcont (k : CutKeys X) : Continuous (f k) := continuous_finsetSum I fun i _ =>
      continuous_const.mul (continuous_maskedBox X (clippedBox X b k) (shellMultiples i) (shellShortMask q i))
    refine projected_mix_energy_le (q := q) univ w f (fun k _ => hw k) hsum
      (fun k _ => hcont k) (by positivity) fun k _ => ?_
    have hcard : (I.card : ℝ) ≤ x X ^ (ε / 4) := calc
      _ ≤ ((shellDivisorTuples q).card : ℝ) := Nat.cast_le.mpr (Finset.card_filter_le _ _)
      _ ≤ (q.divisors.card : ℝ) ^ (5 : ℕ) := by exact_mod_cast shellDivisorTuples_card q
      _ ≤ (x X ^ (ε / 20)) ^ (5 : ℕ) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (h₂ X (by omega) q (NeZero.pos q)
          ((q_le_X (by omega) hq).trans (by omega))) _
      _ = _ := by rw [← Real.rpow_mul_natCast hx₀.le]; push_cast; congr 1; ring
    have h := h₁ X (by omega) (clippedBox X b k) q (hk k) (fixedBox_clipped hb k) hq I
      shellMultiples (shellShortMask q) shellMobius (x X ^ r) (by positivity) (fun i hi => by
        have ⟨hmem, hprod⟩ := Finset.mem_filter.mp hi
        exact ⟨shellMobius_norm_le i, hprod, (shell_masks_dvd hmem).1, (shell_masks_dvd hmem).2⟩)
    refine h.trans ?_
    have he : (x X ^ (ε / 4)) ^ (2 : ℕ) = x X ^ (ε / 2) := by
      rw [← Real.rpow_mul_natCast hx₀.le]; push_cast; congr 1; ring
    calc
      _ ≤ C * (x X ^ (ε / 4)) ^ (2 : ℕ) * (Real.sqrt (x X) / x X ^ r) * x X ^ (ε / 2) := by
        gcongr
      _ = _ := by
        unfold R₀
        rw [he, ← eHalf]
        ring
  let d (q : ℕ) := ∫ β in wideOffset X q, ∑ a ∈ reducedNumerators q,
    ‖taperedLower X b E δ r q a β‖ ^ (2 : ℕ)
  let D (q : ℕ) := ∫ β in wideOffset X q, ∑ a ∈ reducedNumerators q,
    ‖taperedDiscarded X b E δ r q a β‖ ^ (2 : ℕ)
  have hd (q : ℕ) (hq : q ∈ Icc 1 (Q X)) :
      if (q : ℝ) ≤ x X ^ (1 / 2 - r) then d q ≤ R₀ * Real.sqrt (x X) else d q = 0 := by
    let : NeZero q := ⟨by have := (Finset.mem_Icc.mp hq).1; omega⟩
    unfold d taperedLower
    simp_rw [sum_onNumerator (taperedLowerUnit X b E δ r) q _ (fun z => ‖z‖ ^ (2 : ℕ))]
    split_ifs with hq'
    · simp only [taperedLowerUnit, if_pos hq']
      exact hLow q (Finset.mem_Icc.mp hq).2
    · simp only [taperedLowerUnit, if_neg hq', norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
        Finset.sum_const_zero, integral_zero]
  have hD (q : ℕ) (hq : q ∈ Icc 1 (Q X)) :
      D q ≤ R₀ * (Real.sqrt (x X) / x X ^ r) := by
    let : NeZero q := ⟨by have := (Finset.mem_Icc.mp hq).1; omega⟩
    unfold D taperedDiscarded
    simp_rw [sum_onNumerator (taperedDiscardedUnit X b E δ r) q _ (fun z => ‖z‖ ^ (2 : ℕ))]
    by_cases hh : x X ^ (1 / 2 - r) < (q : ℝ)
    · simp only [taperedDiscardedUnit, if_pos hh]
      exact hLarge q (Finset.mem_Icc.mp hq).2
    · simp only [taperedDiscardedUnit, if_neg hh, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
        Finset.sum_const_zero, integral_zero]
      exact mul_nonneg hR₀ (by positivity)
  constructor
  · have h := assigned_unit_moment_le (f := fun q a β => ‖taperedLower X b E δ r q a β‖ ^ (2 : ℕ))
      hc (fun q a => (continuous_taperedLower X b E δ r q a).norm.pow _) (fun _ _ _ => sq_nonneg _)
    refine h.trans ?_
    have hsumd : (∑ q ∈ Icc 1 (Q X), d q) ≤ R₀ * x X ^ (1 - r) := by
      rw [← Finset.sum_subset (Finset.filter_subset _ (Icc 1 (Q X))) (f := d)
        (fun q hq hn => by
          have hn' : ¬ (q : ℝ) ≤ x X ^ (1 / 2 - r) := fun hq' => hn (Finset.mem_filter.mpr ⟨hq, hq'⟩)
          simpa only [if_neg hn'] using hd q hq)]
      apply lower_moduli_sum_le hx₀ hR₀
      intro q hq
      obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hq
      simpa only [if_pos h₂] using hd q h₁
    exact (mul_le_mul_of_nonneg_left hsumd (by norm_num)).trans_eq (by unfold R₀; ring)
  · have h := assigned_unit_moment_le (f := fun q a β => ‖taperedDiscarded X b E δ r q a β‖ ^ (2 : ℕ))
      hc (fun q a => (continuous_taperedDiscarded X b E δ r q a).norm.pow _) (fun _ _ _ => sq_nonneg _)
    refine h.trans ?_
    exact (mul_le_mul_of_nonneg_left (large_divisor_moduli_sum_le hx₀ hR₀ hD) (by norm_num)).trans_eq
      (by unfold R₀; ring)

end

end Goldbach.DoubleSieve5TypeI2Shell

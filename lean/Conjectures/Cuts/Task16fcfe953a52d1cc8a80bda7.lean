import Mathlib
import Conjectures.Goldbach.BinaryShiftThirteen
import Conjectures.Goldbach.DeepThreeQuartersExceptionalZeroCriterion
import Conjectures.Goldbach.DyadicCellShortPrimeFloor
import Conjectures.Goldbach.GmDirichletZeroCount
import Conjectures.Goldbach.SharpMultiplicativeLargeSieve

-- The hybrid density argument for additive windows follows
-- D. Koukoulopoulos, Primes in short arithmetic progressions, section 2.

section
open Finset

namespace PacketExteriorScalarProfile

noncomputable section

set_option maxHeartbeats 2500000 in
def saving : ℝ := 1 / 10000

set_option maxHeartbeats 2500000 in
private theorem card_le_of_positive_indices_le {S : Finset ℕ} {T : ℝ} (hT : 0 ≤ T)
    (hS : ∀ q ∈ S, 1 ≤ q ∧ (q : ℝ) ≤ T) : (S.card : ℝ) ≤ T := by
  have hsub : S ⊆ Icc 1 ⌊T⌋₊ := by
    intro q hq
    exact mem_Icc.mpr ⟨(hS q hq).1, (Nat.le_floor_iff hT).mpr (hS q hq).2⟩
  have hcard : S.card ≤ ⌊T⌋₊ := by
    simpa [Nat.card_Icc] using card_le_card hsub
  exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le hT)

set_option maxHeartbeats 2500000 in
private theorem sum_indices_le_square {S : Finset ℕ} {T : ℝ} (hT : 0 ≤ T)
    (hS : ∀ q ∈ S, 1 ≤ q ∧ (q : ℝ) ≤ T) : ∑ q ∈ S, (q : ℝ) ≤ T^2 := by
  calc
    _ ≤ ∑ _q ∈ S, T := sum_le_sum fun q hq => (hS q hq).2
    _ = (S.card : ℝ)*T := by rw [sum_const, nsmul_eq_mul]
    _ ≤ T^2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (card_le_of_positive_indices_le hT hS) hT

set_option maxHeartbeats 2500000 in
private theorem harmonic_le {x : ℝ} (hx : 1 ≤ x) {D : ℕ} (hD : (D : ℝ) ≤ x) :
    (∑ q ∈ Icc 1 D, (q : ℝ)⁻¹) ≤ 1 + Real.log x := by
  have hlog : Real.log (D : ℝ) ≤ Real.log x := by
    by_cases h : D = 0
    · simpa [h] using Real.log_nonneg hx
    · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)) hD
  calc
    _ = (harmonic D : ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ _ := (harmonic_le_one_add_log D).trans (add_le_add le_rfl hlog)

/- Sum the center counts in the small, intermediate and large denominator ranges. -/
set_option maxHeartbeats 2500000 in
theorem sum_count_le {x A B : ℝ} (hx : 1 ≤ x) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {D U : ℕ} (hD : (D : ℝ) ≤ x^(9/16 : ℝ)) (hU : (U : ℝ)^2 ≤ x)
    (C : ℕ → ℝ) (hSmall : ∀ q ∈ Icc 1 D, C q ≤ 2*(q : ℝ))
    (hEarly : ∀ q ∈ Icc 1 D, x^(15/56 : ℝ) ≤ (q : ℝ) → q < U →
      C q ≤ A*x^(-saving)*(q : ℝ) + 2)
    (hLate : ∀ q ∈ Icc 1 D, U ≤ q → C q ≤ B*x^(-(13/100 : ℝ))*(q : ℝ) + 2) :
    (∑ q ∈ Icc 1 D, C q) ≤ (4+A+B)*x^(1-saving) := by
  classical
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  let small := (Icc 1 D).filter (fun q : ℕ => (q : ℝ) < x^(15/56 : ℝ))
  let early := (Icc 1 D).filter (fun q => q < U)
  have hsmall : (∑ q ∈ small, (q : ℝ)) ≤ x^((15/56 : ℝ)*2) := by
    rw [Real.rpow_mul hx0.le, Real.rpow_two]
    refine sum_indices_le_square (by positivity) (fun q hq => ?_)
    have hq' := mem_filter.mp hq
    exact ⟨(mem_Icc.mp hq'.1).1, hq'.2.le⟩
  have hearly : (∑ q ∈ early, (q : ℝ)) ≤ x := by
    refine (sum_indices_le_square (show 0 ≤ (U : ℝ) by positivity) (fun q hq => ?_)).trans hU
    have hq' := mem_filter.mp hq
    exact ⟨(mem_Icc.mp hq'.1).1, Nat.cast_le.mpr hq'.2.le⟩
  have htotal : (∑ q ∈ Icc 1 D, (q : ℝ)) ≤ x^((9/16 : ℝ)*2) := by
    rw [Real.rpow_mul hx0.le, Real.rpow_two]
    refine sum_indices_le_square (by positivity) (fun q hq => ?_)
    exact ⟨(mem_Icc.mp hq).1, (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans hD⟩
  have hpoint (q : ℕ) (hq : q ∈ Icc 1 D) : C q ≤
      2 + (if (q : ℝ) < x^(15/56 : ℝ) then 2*(q : ℝ) else 0) +
        (if q < U then A*x^(-saving)*(q : ℝ) else 0) + B*x^(-(13/100 : ℝ))*(q : ℝ) := by
    have hl0 : 0 ≤ B*x^(-(13/100 : ℝ))*(q : ℝ) := by positivity
    by_cases hs : (q : ℝ) < x^(15/56 : ℝ)
    · simp only [hs, ite_true]
      have he0 : 0 ≤ if q < U then A*x^(-saving)*(q : ℝ) else 0 := by
        split_ifs <;> positivity
      linarith only [hSmall q hq, he0, hl0]
    · simp only [hs, ite_false]
      by_cases he : q < U
      · simp only [he, ite_true]
        linarith only [hEarly q hq (le_of_not_gt hs) he, hl0]
      · simp only [he, ite_false]
        linarith only [hLate q hq (le_of_not_gt he)]
  have hD' : (D : ℝ) ≤ x^(1-saving) := hD.trans
    (Real.rpow_le_rpow_of_exponent_le hx (by norm_num [saving]))
  have hsmall' := hsmall.trans (Real.rpow_le_rpow_of_exponent_le hx
    (show (15/56 : ℝ)*2 ≤ 1-saving by norm_num [saving]))
  have hearly' : A*x^(-saving)*x = A*x^(1-saving) := by
    rw [sub_eq_add_neg, Real.rpow_add hx0, Real.rpow_one]
    ring
  have hlate' : x^(-(13/100 : ℝ))*x^((9/16 : ℝ)*2) ≤ x^(1-saving) := by
    rw [← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num [saving])
  calc
    _ ≤ ∑ q ∈ Icc 1 D, (2 + (if (q : ℝ) < x^(15/56 : ℝ) then 2*(q : ℝ) else 0) +
          (if q < U then A*x^(-saving)*(q : ℝ) else 0) + B*x^(-(13/100 : ℝ))*(q : ℝ)) :=
      sum_le_sum hpoint
    _ = 2*(D : ℝ) + 2*(∑ q ∈ small, (q : ℝ)) + A*x^(-saving)*(∑ q ∈ early, (q : ℝ)) +
          B*x^(-(13/100 : ℝ))*(∑ q ∈ Icc 1 D, (q : ℝ)) := by
      simp only [small, early, sum_add_distrib, ← sum_filter, ← mul_sum,
        sum_const, nsmul_eq_mul, Nat.card_Icc, add_tsub_cancel_right]
      ring
    _ ≤ 2*x^(1-saving) + 2*x^(1-saving) + A*x^(1-saving) + B*x^(1-saving) := by
      refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
      · exact mul_le_mul_of_nonneg_left hD' (by norm_num)
      · exact mul_le_mul_of_nonneg_left hsmall' (by norm_num)
      · exact (mul_le_mul_of_nonneg_left hearly (by positivity)).trans_eq hearly'
      · calc
          _ ≤ B*x^(-(13/100 : ℝ))*x^((9/16 : ℝ)*2) :=
            mul_le_mul_of_nonneg_left htotal (by positivity)
          _ = B*(x^(-(13/100 : ℝ))*x^((9/16 : ℝ)*2)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hlate' hB
    _ = _ := by ring

set_option maxHeartbeats 2500000 in
private theorem scaled_div_le {x : ℝ} (hx : 0 < x) {P : ℕ}
    (hP : x^(2/7 : ℝ)/2 ≤ (P : ℝ)) (y : ℝ) :
    4*x^(y+1)/(P : ℝ) ≤ 8*x^(y+1-2/7) := by
  have hpow : 0 < x^(2/7 : ℝ) := Real.rpow_pos_of_pos hx _
  calc
    _ ≤ 4*x^(y+1)/(x^(2/7 : ℝ)/2) :=
      div_le_div_of_nonneg_left (by positivity) (half_pos hpow) hP
    _ = 8*x^(y+1-2/7) := by
      rw [Real.rpow_sub hx]
      field_simp [hpow.ne']
      ring

/- Sum the aligned center weights, retaining the contribution of the two grid endpoints. -/
set_option maxHeartbeats 2500000 in
theorem sum_aligned_le {x A B : ℝ} (hx : 1 ≤ x) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {D U P : ℕ} (hD : (D : ℝ) ≤ x) (hP : x^(2/7 : ℝ)/2 ≤ (P : ℝ))
    (C : ℕ → ℝ) (hSmall : ∀ q ∈ Icc 1 D, C q ≤ 2*(q : ℝ))
    (hEarly : ∀ q ∈ Icc 1 D, x^(15/56 : ℝ) ≤ (q : ℝ) → q < U →
      C q ≤ A*x^(-saving)*(q : ℝ) + 2)
    (hLate : ∀ q ∈ Icc 1 D, U ≤ q → C q ≤ B*x^(-(13/100 : ℝ))*(q : ℝ) + 2) :
    (∑ q ∈ Icc 1 D, C q*(2*x)/((q : ℝ)*(max P q : ℕ))) ≤
      (16+2*(A+B))*(1+Real.log x)*x^(1-saving) := by
  classical
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hP0 : 0 < (P : ℝ) := (by positivity : 0 < x^(2/7 : ℝ)/2).trans_le hP
  let small := (Icc 1 D).filter (fun q : ℕ => (q : ℝ) < x^(15/56 : ℝ))
  have hsmall : (small.card : ℝ) ≤ x^(15/56 : ℝ) := by
    refine card_le_of_positive_indices_le (by positivity) (fun q hq => ?_)
    have hq' := mem_filter.mp hq
    exact ⟨(mem_Icc.mp hq'.1).1, hq'.2.le⟩
  have hxlog : 1 ≤ 1+Real.log x := by linarith only [Real.log_nonneg hx]
  have hPterm : 4*x/(P : ℝ) ≤ 8*x^(1-saving) := by
    have hs := scaled_div_le hx0 hP 0
    rw [zero_add, Real.rpow_one] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx
      (by norm_num [saving])) (by norm_num))
  have hSmallTerm : (small.card : ℝ)*(4*x/(P : ℝ)) ≤ 8*x^(1-saving) := by
    calc
      _ ≤ x^(15/56 : ℝ)*(4*x/(P : ℝ)) := mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = 4*x^((15/56 : ℝ)+1)/(P : ℝ) := by
        rw [Real.rpow_add hx0, Real.rpow_one]
        ring
      _ ≤ _ := (scaled_div_le hx0 hP (15/56)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx
          (by norm_num [saving])) (by norm_num))
  have hMainRW : (A+B)*x^(-saving)*(2*x) = 2*(A+B)*x^(1-saving) := by
    rw [sub_eq_add_neg, Real.rpow_add hx0, Real.rpow_one]
    ring
  have hpoint (q : ℕ) (hq : q ∈ Icc 1 D) :
      C q*(2*x)/((q : ℝ)*(max P q : ℕ)) ≤
        (if (q : ℝ) < x^(15/56 : ℝ) then 4*x/(P : ℝ) else 0) +
          (2*(A+B)*x^(1-saving))*(q : ℝ)⁻¹ + (4*x/(P : ℝ))*(q : ℝ)⁻¹ := by
    have hq0 : 0 < (q : ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hq).1
    have hmaxP : (P : ℝ) ≤ (max P q : ℕ) := Nat.cast_le.mpr (le_max_left P q)
    have hmaxq : (q : ℝ) ≤ (max P q : ℕ) := Nat.cast_le.mpr (le_max_right P q)
    have hmax0 := hP0.trans_le hmaxP
    have hden0 := mul_pos hq0 hmax0
    by_cases hs : (q : ℝ) < x^(15/56 : ℝ)
    · simp only [hs, ite_true]
      have hmain0 : 0 ≤ (2*(A+B)*x^(1-saving))*(q : ℝ)⁻¹ := by positivity
      have hend0 : 0 ≤ (4*x/(P : ℝ))*(q : ℝ)⁻¹ := by positivity
      calc
        _ ≤ (2*(q : ℝ))*(2*x)/((q : ℝ)*(max P q : ℕ)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hSmall q hq) (by positivity)) hden0.le
        _ = 4*x/(max P q : ℕ) := by
          field_simp [hq0.ne', hmax0.ne']
          ring
        _ ≤ 4*x/(P : ℝ) := div_le_div_of_nonneg_left (by positivity) hP0 hmaxP
        _ ≤ _ := by linarith only [hmain0, hend0]
    · simp only [hs, ite_false, zero_add]
      have hCount : C q ≤ (A+B)*x^(-saving)*(q : ℝ)+2 := by
        by_cases he : q < U
        · refine (hEarly q hq (le_of_not_gt hs) he).trans (add_le_add ?_ le_rfl)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) (by positivity)) hq0.le
        · refine (hLate q hq (le_of_not_gt he)).trans (add_le_add ?_ le_rfl)
          refine mul_le_mul_of_nonneg_right (mul_le_mul (le_add_of_nonneg_left hA) ?_ ?_ ?_) hq0.le
          · exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num [saving])
          · positivity
          · positivity
      have hmain := div_le_div_of_nonneg_left
        (show 0 ≤ 2*(A+B)*x^(1-saving) by positivity) hq0 hmaxq
      have hend := div_le_div_of_nonneg_left (show 0 ≤ 4*x by positivity)
        (mul_pos hq0 hP0) (mul_le_mul_of_nonneg_left hmaxP hq0.le)
      calc
        _ ≤ ((A+B)*x^(-saving)*(q : ℝ)+2)*(2*x)/((q : ℝ)*(max P q : ℕ)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCount (by positivity)) hden0.le
        _ = (2*(A+B)*x^(1-saving))/(max P q : ℕ) + 4*x/((q : ℝ)*(max P q : ℕ)) := by
          rw [← hMainRW]
          field_simp [hq0.ne', hmax0.ne']
          ring
        _ ≤ (2*(A+B)*x^(1-saving))/(q : ℝ) + 4*x/((q : ℝ)*(P : ℝ)) := add_le_add hmain hend
        _ = _ := by ring
  have hharm := harmonic_le hx hD
  calc
    _ ≤ ∑ q ∈ Icc 1 D, ((if (q : ℝ) < x^(15/56 : ℝ) then 4*x/(P : ℝ) else 0) +
          (2*(A+B)*x^(1-saving))*(q : ℝ)⁻¹ + (4*x/(P : ℝ))*(q : ℝ)⁻¹) :=
      sum_le_sum hpoint
    _ = (small.card : ℝ)*(4*x/(P : ℝ)) + (2*(A+B)*x^(1-saving))*(∑ q ∈ Icc 1 D, (q : ℝ)⁻¹) +
          (4*x/(P : ℝ))*(∑ q ∈ Icc 1 D, (q : ℝ)⁻¹) := by
      simp only [sum_add_distrib, ← sum_filter, small, sum_const, nsmul_eq_mul, ← mul_sum]
    _ ≤ 8*x^(1-saving) + (2*(A+B)*x^(1-saving))*(1+Real.log x) + (8*x^(1-saving))*(1+Real.log x) := by
      exact add_le_add (add_le_add hSmallTerm (mul_le_mul_of_nonneg_left hharm (by positivity)))
        (mul_le_mul hPterm hharm (sum_nonneg fun q _ => by positivity) (by positivity))
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hxlog (show 0 ≤ 8*x^(1-saving) by positivity)
      nlinarith only [h]

end

end PacketExteriorScalarProfile


open MeasureTheory
open scoped BigOperators ENNReal

namespace PacketExteriorGrid

/- The half-open cell of width `1 / q` centered at `a / q`. -/
set_option maxHeartbeats 2500000 in
noncomputable def centerCell (q a : ℕ) : Set ℝ :=
  Set.Ioc (((a : ℝ) - 1 / 2) / (q : ℝ)) (((a : ℝ) + 1 / 2) / (q : ℝ))

set_option maxHeartbeats 2500000 in
theorem centerCell_disjoint_of_lt {q a b : ℕ} (hq : 0 < q) (hab : a < b) :
    Disjoint (centerCell q a) (centerCell q b) := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have habR : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hab
  have hbounds : (a : ℝ) + 1 / 2 ≤ (b : ℝ) - 1 / 2 := by linarith only [habR]
  unfold centerCell
  exact Set.Ioc_disjoint_Ioc_of_le ((div_le_div_iff_of_pos_right hqR).mpr hbounds)

set_option maxHeartbeats 2500000 in
theorem centerCell_volume (q a : ℕ) :
    volume (centerCell q a) = ENNReal.ofReal (1 / (q : ℝ)) := by
  have h : (a : ℝ) + 1 / 2 - ((a : ℝ) - 1 / 2) = 1 := by ring
  rw [centerCell, Real.volume_Ioc, ← sub_div, h]

set_option maxHeartbeats 2500000 in
theorem volume_biUnion_centerCell {q : ℕ} (hq : 0 < q) (s : Finset ℕ) :
    volume (⋃ a ∈ s, centerCell q a) = ENNReal.ofReal ((s.card : ℝ) / (q : ℝ)) := by
  have hd : (s : Set ℕ).PairwiseDisjoint (centerCell q) := by
    intro a _ b _ hab
    rcases lt_or_gt_of_ne hab with h | h
    · exact centerCell_disjoint_of_lt hq h
    · exact (centerCell_disjoint_of_lt hq h).symm
  rw [measure_biUnion_finset hd (fun _ _ => measurableSet_Ioc)]
  simp only [centerCell_volume, Finset.sum_const, nsmul_eq_mul]
  rw [div_eq_mul_inv (s.card : ℝ) (q : ℝ),
    ENNReal.ofReal_mul (Nat.cast_nonneg s.card), ENNReal.ofReal_natCast, one_div]

set_option maxHeartbeats 2500000 in
theorem card_div_le_volume {q : ℕ} (hq : 0 < q) (s : Finset ℕ) {E : Set ℝ}
    (hcover : ∀ a ∈ s, centerCell q a ⊆ E) :
    ENNReal.ofReal ((s.card : ℝ) / (q : ℝ)) ≤ volume E := by
  rw [← volume_biUnion_centerCell hq s]
  exact measure_mono <| Set.iUnion_subset fun a => Set.iUnion_subset fun ha => hcover a ha

set_option maxHeartbeats 2500000 in
theorem card_div_le_volumeReal {q : ℕ} (hq : 0 < q) (s : Finset ℕ) {E : Set ℝ}
    (hE : E ⊆ Set.Icc (0 : ℝ) 1)
    (hcover : ∀ a ∈ s, centerCell q a ⊆ E) :
    (s.card : ℝ) / (q : ℝ) ≤ volume.real E := by
  have hfinite : volume E ≠ ∞ :=
    measure_ne_top_of_subset hE (by simp [Real.volume_Icc])
  have hbound := ENNReal.toReal_mono hfinite (card_div_le_volume hq s hcover)
  rw [ENNReal.toReal_ofReal (div_nonneg (Nat.cast_nonneg s.card) (Nat.cast_nonneg q))] at hbound
  exact hbound

/- The two endpoint numerators can be retained without any covering condition on their cells. -/
set_option maxHeartbeats 2500000 in
theorem card_div_le_volumeReal_add_endpoints {q : ℕ} (hq : 0 < q) (s : Finset ℕ)
    (hindices : ∀ a ∈ s, a ≤ q) {E : Set ℝ}
    (hE : E ⊆ Set.Icc (0 : ℝ) 1)
    (hcover : ∀ a ∈ s, 0 < a → a < q → centerCell q a ⊆ E) :
    (s.card : ℝ) / (q : ℝ) ≤ volume.real E + 2 / (q : ℝ) := by
  classical
  let interior := (s.erase 0).erase q
  let ends : Finset ℕ := {0, q}
  have hs : s ⊆ interior ∪ ends := by
    intro a ha
    by_cases ha0 : a = 0
    · exact Finset.mem_union_right _ (by simp [ends, ha0])
    by_cases haq : a = q
    · exact Finset.mem_union_right _ (by simp [ends, haq])
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr
        ⟨haq, Finset.mem_erase.mpr ⟨ha0, ha⟩⟩)
  have hends : ends.card = 2 := Finset.card_pair_eq_two_iff.mpr hq.ne'.symm
  have hcard : s.card ≤ interior.card + 2 := by
    calc
      _ ≤ (interior ∪ ends).card := Finset.card_le_card hs
      _ ≤ interior.card + ends.card := Finset.card_union_le _ _
      _ = _ := by rw [hends]
  have hinterior : (interior.card : ℝ) / (q : ℝ) ≤ volume.real E := by
    apply card_div_le_volumeReal hq interior hE
    intro a ha
    obtain ⟨haq, ha'⟩ := Finset.mem_erase.mp ha
    obtain ⟨ha0, has⟩ := Finset.mem_erase.mp ha'
    exact hcover a has (Nat.pos_of_ne_zero ha0) (lt_of_le_of_ne (hindices a has) haq)
  calc
    (s.card : ℝ) / (q : ℝ) ≤ ((interior.card : ℝ) + 2) / (q : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg q)
    _ = (interior.card : ℝ) / (q : ℝ) + 2 / (q : ℝ) := add_div _ _ _
    _ ≤ _ := add_le_add hinterior le_rfl

end PacketExteriorGrid


open scoped BigOperators

namespace PacketExteriorGrid

/- The sum over the first `m` packet frequencies `2, 4, …, 2^m`. -/
set_option maxHeartbeats 2500000 in
noncomputable def dyadicCosineSum (m : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)

set_option maxHeartbeats 2500000 in
private theorem sum_dyadic_frequency_le (m : ℕ) :
    (∑ j ∈ Finset.range m, (2 : ℝ) ^ (j + 1)) ≤ 2 * (2 : ℝ)^m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ]
    calc
      _ ≤ 2 * (2 : ℝ)^m + (2 : ℝ)^(m + 1) := add_le_add ih le_rfl
      _ = _ := by rw [pow_succ]; ring

set_option maxHeartbeats 2500000 in
theorem abs_dyadicCosineSum_sub_le (m : ℕ) (x y : ℝ) :
    |dyadicCosineSum m x - dyadicCosineSum m y| ≤
      (4 * Real.pi * (2 : ℝ)^m) * |x - y| := by
  unfold dyadicCosineSum
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ Finset.range m,
        |Real.cos (2 * Real.pi * (2 : ℝ)^(j + 1) * x) -
          Real.cos (2 * Real.pi * (2 : ℝ)^(j + 1) * y)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range m, (2 * Real.pi * (2 : ℝ)^(j + 1)) * |x - y| := by
      apply Finset.sum_le_sum
      intro j _
      refine (Real.abs_cos_sub_cos_le _ _).trans_eq ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * (2 : ℝ)^(j + 1))]
    _ = (2 * Real.pi * (∑ j ∈ Finset.range m, (2 : ℝ)^(j + 1))) * |x - y| := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ (2 * Real.pi * (2 * (2 : ℝ)^m)) * |x - y| :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sum_dyadic_frequency_le m) (by positivity))
        (abs_nonneg _)
    _ = _ := by ring

set_option maxHeartbeats 2500000 in
theorem abs_dyadicCosineSum_sub_le_of_le_grid
    {q m : ℕ} (hq : 0 < q) (hm : m ≤ Nat.log 2 q) {x y : ℝ}
    (hxy : |x - y| ≤ 1 / (q : ℝ)) :
    |dyadicCosineSum m x - dyadicCosineSum m y| ≤ 4 * Real.pi := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hpow : (2 : ℝ)^m ≤ (q : ℝ) := by exact_mod_cast Nat.pow_le_of_le_log hq.ne' hm
  calc
    _ ≤ (4 * Real.pi * (2 : ℝ)^m) * |x - y| := abs_dyadicCosineSum_sub_le m x y
    _ ≤ (4 * Real.pi * (q : ℝ)) * (1 / (q : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity)) hxy (abs_nonneg _) (by positivity)
    _ = _ := by rw [mul_assoc, one_div, mul_inv_cancel₀ hqR.ne', mul_one]

end PacketExteriorGrid


open MeasureTheory Filter
open scoped BigOperators Topology ENNReal

namespace PacketExteriorGrid

noncomputable section

/- A strict superlevel set for the dyadic cosine sum on the unit interval. -/
set_option maxHeartbeats 2500000 in
def packetTailRegion (m : ℕ) (level : ℝ) : Set ℝ :=
  Set.Icc (0 : ℝ) 1 ∩ {x | level < dyadicCosineSum m x}

/- Every interior numerator has a point above the full packet threshold in
the closed interval of radius `1 / (2 * q)` around its center. -/
set_option maxHeartbeats 2500000 in
def ResonantCenterWitnesses (L q : ℕ) (s : Finset ℕ) : Prop :=
  ∀ a ∈ s, 0 < a → a < q → ∃ y : ℝ,
    |y - (a : ℝ) / (q : ℝ)| ≤ 1 / (2 * (q : ℝ)) ∧
      (L : ℝ) / 2 < dyadicCosineSum L y

set_option maxHeartbeats 2500000 in
private theorem half_div (q : ℕ) :
    (1 / 2 : ℝ) / (q : ℝ) = 1 / (2 * (q : ℝ)) := by
  by_cases hq : (q : ℝ) = 0
  · simp [hq]
  · field_simp [hq]

set_option maxHeartbeats 2500000 in
private theorem add_half_inverse (q : ℕ) (hq : (0 : ℝ) < q) :
    (1 : ℝ) / (2 * (q : ℝ)) + 1 / (2 * (q : ℝ)) = 1 / (q : ℝ) := by
  rw [← add_div]
  field_simp [hq.ne']
  norm_num

set_option maxHeartbeats 2500000 in
theorem centerCell_subset_unitInterval {q a : ℕ} (ha : 0 < a) (haq : a < q) :
    centerCell q a ⊆ Set.Icc (0 : ℝ) 1 := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (ha.trans haq)
  have hal : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hau : (a : ℝ) + 1 ≤ q := by exact_mod_cast Nat.succ_le_of_lt haq
  intro x hx
  change (((a : ℝ) - 1 / 2) / q < x) ∧ (x ≤ ((a : ℝ) + 1 / 2) / q) at hx
  refine ⟨(div_nonneg (by linarith only [hal]) hq.le).trans hx.1.le, hx.2.trans ?_⟩
  exact (div_le_iff₀ hq).mpr (by linarith only [hau])

set_option maxHeartbeats 2500000 in
theorem centerCell_abs_sub_center_le {q a : ℕ} {x : ℝ} (hx : x ∈ centerCell q a) :
    |x - (a : ℝ) / (q : ℝ)| ≤ 1 / (2 * (q : ℝ)) := by
  simp only [centerCell, Set.mem_Ioc, sub_div, add_div, half_div] at hx
  exact abs_le.mpr ⟨by linarith only [hx.1], by linarith only [hx.2]⟩

set_option maxHeartbeats 2500000 in
theorem abs_sub_le_of_centerCell_and_witness {q a : ℕ} (hq : 0 < q) {x y : ℝ}
    (hx : x ∈ centerCell q a) (hy : |y - (a : ℝ) / (q : ℝ)| ≤ 1 / (2 * (q : ℝ))) :
    |x - y| ≤ 1 / (q : ℝ) := by
  calc
    |x - y| ≤ |x - (a : ℝ) / (q : ℝ)| + |(a : ℝ) / (q : ℝ) - y| := abs_sub_le _ _ _
    _ ≤ 1 / (2 * (q : ℝ)) + 1 / (2 * (q : ℝ)) := by
      exact add_le_add (centerCell_abs_sub_center_le hx) (by simpa only [abs_sub_comm] using hy)
    _ = _ := add_half_inverse q (Nat.cast_pos.mpr hq)

/- For an interior center and a witness in the unit interval, the integer shift
in the circular-distance inequality must vanish. -/
set_option maxHeartbeats 2500000 in
theorem abs_sub_center_le_of_periodic_ball {q a : ℕ} (ha : 0 < a) (haq : a < q)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hball : ∃ k : ℤ, |y - (a : ℝ) / (q : ℝ) - (k : ℝ)| ≤ 1 / (2 * (q : ℝ))) :
    |y - (a : ℝ) / (q : ℝ)| ≤ 1 / (2 * (q : ℝ)) := by
  obtain ⟨k, hk⟩ := hball
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr (ha.trans haq)
  have hr : (0 : ℝ) < 1 / (2 * (q : ℝ)) := by positivity
  have hlow : 1 / (q : ℝ) ≤ (a : ℝ) / (q : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast ha) hqR.le
  have hau : (a : ℝ) + 1 ≤ q := by exact_mod_cast Nat.succ_le_of_lt haq
  have hupper : (a : ℝ) / (q : ℝ) + 1 / (q : ℝ) ≤ 1 := by
    rw [← add_div]
    exact (div_le_iff₀ hqR).mpr (by simpa using hau)
  have hspan := add_half_inverse q hqR
  have hends := abs_le.mp hk
  have hkl : (-1 : ℝ) < (k : ℝ) := by linarith only [hupper, hr, hspan, hends.2, hy.1]
  have hkr : (k : ℝ) < 1 := by linarith only [hlow, hr, hspan, hends.1, hy.2]
  have hklZ : (-1 : ℤ) < k := by exact_mod_cast hkl
  have hkrZ : k < (1 : ℤ) := by exact_mod_cast hkr
  have hk0 : k = 0 := by omega
  simpa only [hk0, Int.cast_zero, sub_zero] using hk

set_option maxHeartbeats 2500000 in
theorem resonantCenterWitnesses_of_periodic_ball {L q : ℕ} {s : Finset ℕ}
    (h : ∀ a ∈ s, 0 < a → a < q → ∃ y ∈ Set.Icc (0 : ℝ) 1,
      (∃ k : ℤ, |y - (a : ℝ) / (q : ℝ) - (k : ℝ)| ≤ 1 / (2 * (q : ℝ))) ∧
      (L : ℝ) / 2 < dyadicCosineSum L y) : ResonantCenterWitnesses L q s := by
  intro a hs ha haq
  obtain ⟨y, hy, hball, hw⟩ := h a hs ha haq
  exact ⟨y, abs_sub_center_le_of_periodic_ball ha haq hy hball, hw⟩

set_option maxHeartbeats 2500000 in
theorem dyadicCosineSum_le_add_sub {m L : ℕ} (hm : m ≤ L) (x : ℝ) :
    dyadicCosineSum L x ≤ dyadicCosineSum m x + ((L : ℝ) - (m : ℝ)) := by
  let f (j : ℕ) := Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * x)
  have hL : m + (L - m) = L := Nat.add_sub_of_le hm
  change (∑ j ∈ Finset.range L, f j) ≤ (∑ j ∈ Finset.range m, f j) + _
  calc
    _ = ∑ j ∈ Finset.range (m + (L - m)), f j := by rw [hL]
    _ = (∑ j ∈ Finset.range m, f j) + ∑ j ∈ Finset.range (L - m), f (m + j) :=
      Finset.sum_range_add f m (L - m)
    _ ≤ (∑ j ∈ Finset.range m, f j) + ∑ _j ∈ Finset.range (L - m), (1 : ℝ) := by
      exact add_le_add le_rfl (Finset.sum_le_sum fun _ _ => Real.cos_le_one _)
    _ = _ := by simp [Nat.cast_sub hm]

set_option maxHeartbeats 2500000 in
theorem centerCell_subset_packetTail {m L q a : ℕ} (ha : 0 < a) (haq : a < q)
    (hmL : m ≤ L) (hmq : m ≤ Nat.log 2 q)
    {y : ℝ} (hy : |y - (a : ℝ) / (q : ℝ)| ≤ 1 / (2 * (q : ℝ)))
    (hLy : (L : ℝ) / 2 < dyadicCosineSum L y) :
    centerCell q a ⊆ packetTailRegion m ((m : ℝ) - (L : ℝ) / 2 - 4 * Real.pi) := by
  intro x hx
  refine ⟨centerCell_subset_unitInterval ha haq hx, ?_⟩
  change (m : ℝ) - (L : ℝ)/2 - 4 * Real.pi < dyadicCosineSum m x
  have hmn := dyadicCosineSum_le_add_sub hmL y
  have hxy := abs_sub_le_of_centerCell_and_witness (ha.trans haq) hx hy
  have hcos := abs_dyadicCosineSum_sub_le_of_le_grid (ha.trans haq) hmq hxy
  have hcos' := (abs_le.mp hcos).1
  linarith only [hLy, hmn, hcos']

set_option maxHeartbeats 2500000 in
theorem card_resonant_centers_div_le_tail {m L q : ℕ} (hq : 0 < q)
    (hmL : m ≤ L) (hmq : m ≤ Nat.log 2 q) (s : Finset ℕ)
    (hindices : ∀ a ∈ s, a ≤ q) (hW : ResonantCenterWitnesses L q s) :
    (s.card : ℝ) / (q : ℝ) ≤
      volume.real (packetTailRegion m ((m : ℝ) - (L : ℝ)/2 - 4 * Real.pi)) +
        2 / (q : ℝ) := by
  apply card_div_le_volumeReal_add_endpoints hq s hindices Set.inter_subset_left
  intro a hs ha haq
  obtain ⟨y, hy, hLy⟩ := hW a hs ha haq
  exact centerCell_subset_packetTail ha haq hmL hmq hy hLy

set_option maxHeartbeats 2500000 in
theorem packetTailRegion_subset {m : ℕ} {c d : ℝ} (h : c ≤ d) :
    packetTailRegion m d ⊆ packetTailRegion m c :=
  fun _ ⟨hx, hx'⟩ => ⟨hx, h.trans_lt hx'⟩

set_option maxHeartbeats 2500000 in
theorem volumeReal_packetTailRegion_mono {m : ℕ} {c d : ℝ} (h : c ≤ d) :
    volume.real (packetTailRegion m d) ≤ volume.real (packetTailRegion m c) := by
  have hfin : volume (packetTailRegion m c) ≠ ∞ :=
    measure_ne_top_of_subset Set.inter_subset_left (by simp [Real.volume_Icc])
  exact ENNReal.toReal_mono hfin (measure_mono (packetTailRegion_subset h))

end

end PacketExteriorGrid


open MeasureTheory Filter
open scoped Topology

namespace PacketExteriorGrid

noncomputable section

set_option maxHeartbeats 2500000 in
def packetLength (n : ℕ) : ℕ := max 1 (Nat.log 2 n / 2)

set_option maxHeartbeats 2500000 in
def earlyGridExponent : ℝ := (15 / 56 : ℝ) / (2048 * Real.log 2)

set_option maxHeartbeats 2500000 in
theorem earlyGridExponent_pos : 0 < earlyGridExponent := by
  unfold earlyGridExponent
  exact div_pos (by norm_num) (mul_pos (by norm_num) (Real.log_pos (by norm_num)))

set_option maxHeartbeats 2500000 in
private theorem log_nat_lt_succ_logTwo {q : ℕ} (hq : 0 < q) :
    Real.log (q : ℝ) < ((Nat.log 2 q : ℝ) + 1) * Real.log 2 := by
  have hlt : (q : ℝ) < (2 : ℝ)^(Nat.log 2 q + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) q
  simpa only [Real.log_pow, Nat.cast_add, Nat.cast_one] using
    Real.log_lt_log (Nat.cast_pos.mpr hq) hlt

set_option maxHeartbeats 2500000 in
private theorem two_mul_packetLength_le_logTwo {n : ℕ} (hn : 4 ≤ n) :
    2 * packetLength n ≤ Nat.log 2 n := by
  have hnLog : 2 ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2^2 ≤ n from hn)
  have hdiv : 1 ≤ Nat.log 2 n / 2 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < (2 : ℕ))).mpr (by simpa using hnLog)
  rw [packetLength, max_eq_right hdiv]
  have heq := Nat.div_add_mod (Nat.log 2 n) 2
  omega

set_option maxHeartbeats 2500000 in
theorem twice_packetLength_mul_logTwo_le_log {n : ℕ} (hn : 4 ≤ n) :
    2 * (packetLength n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
  have hn0 : n ≠ 0 := by omega
  have hpow : (2 : ℝ)^(2 * packetLength n) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_le_of_le_log hn0 (two_mul_packetLength_le_logTwo hn)
  simpa only [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] using
    Real.log_le_log (by positivity : 0 < (2 : ℝ)^(2 * packetLength n)) hpow

set_option maxHeartbeats 2500000 in
theorem log_le_twice_succ_packetLength_mul_logTwo {n : ℕ} (hn : 0 < n) :
    Real.log (n : ℝ) ≤ (2 * (packetLength n : ℝ) + 2) * Real.log 2 := by
  have hdiv : Nat.log 2 n / 2 ≤ packetLength n := le_max_right _ _
  have hmod := Nat.mod_lt (Nat.log 2 n) (by decide : 0 < 2)
  have heq := Nat.div_add_mod (Nat.log 2 n) 2
  have hnat : Nat.log 2 n + 1 ≤ 2 * packetLength n + 2 := by omega
  have hcoef : (Nat.log 2 n : ℝ) + 1 ≤ 2 * (packetLength n : ℝ) + 2 := by
    exact_mod_cast hnat
  exact (log_nat_lt_succ_logTwo hn).le.trans
    (mul_le_mul_of_nonneg_right hcoef (Real.log_pos (by norm_num)).le)

set_option maxHeartbeats 2500000 in
private theorem early_log_bound {n q : ℕ} (hn : 0 < n) (hq : 0 < q)
    (hcap : (n : ℝ)^(15/56 : ℝ) ≤ (q : ℝ)) :
    (15/56 : ℝ) * Real.log (n : ℝ) ≤ ((Nat.log 2 q : ℝ) + 1) * Real.log 2 := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hnR _) hcap
  rw [Real.log_rpow hnR] at hlog
  exact hlog.trans (log_nat_lt_succ_logTwo hq).le

set_option maxHeartbeats 2500000 in
theorem eventually_early_grid_threshold :
    ∀ᶠ n : ℕ in atTop, 4 ≤ n ∧
      (31/32 + 4 * Real.pi) * Real.log 2 ≤ (17/1792 : ℝ) * Real.log (n : ℝ) := by
  have ht : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hb := (tendsto_atTop.1 ht)
    (((31/32 + 4 * Real.pi) * Real.log 2) / (17/1792 : ℝ))
  filter_upwards [eventually_ge_atTop (4 : ℕ), hb] with n hn h
  refine ⟨hn, ?_⟩
  have hp := (div_le_iff₀ (by norm_num : (0 : ℝ) < 17/1792)).mp h
  simpa only [mul_comm (17/1792 : ℝ) (Real.log (n : ℝ))] using hp

set_option maxHeartbeats 2500000 in
private theorem early_threshold_le {n q : ℕ} (hn : 4 ≤ n) (hq : 0 < q)
    (hcap : (n : ℝ)^(15/56 : ℝ) ≤ (q : ℝ))
    (hlarge : (31/32 + 4 * Real.pi) * Real.log 2 ≤ (17/1792 : ℝ) * Real.log (n : ℝ)) :
    (Nat.log 2 q : ℝ) / 32 ≤
      (Nat.log 2 q : ℝ) - (packetLength n : ℝ)/2 - 4 * Real.pi := by
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm := early_log_bound (show 0 < n by omega) hq hcap
  have hL := twice_packetLength_mul_logTwo_le_log hn
  by_contra h
  have hlt := mul_lt_mul_of_pos_right (lt_of_not_ge h) hpos
  nlinarith only [hm, hL, hlarge, hlt]

set_option maxHeartbeats 2500000 in
private theorem early_exponential_le {n q : ℕ} (hn : 0 < n) (hq : 0 < q)
    (hcap : (n : ℝ)^(15/56 : ℝ) ≤ (q : ℝ)) :
    Real.exp (-(Nat.log 2 q : ℝ) / 2048) ≤
      Real.exp (1/2048 : ℝ) * (n : ℝ)^(-earlyGridExponent) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := (div_le_iff₀ hpos).mpr (early_log_bound hn hq hcap)
  have hc : Real.log (n : ℝ) * earlyGridExponent =
      ((15/56 : ℝ) * Real.log (n : ℝ) / Real.log 2) / 2048 := by
    unfold earlyGridExponent
    field_simp [hpos.ne']
  rw [Real.rpow_def_of_pos hnR, ← Real.exp_add, mul_neg, hc]
  exact Real.exp_le_exp.mpr (by linarith only [hlog])

set_option maxHeartbeats 2500000 in
theorem card_resonant_centers_div_le_early
    {n q : ℕ} (hn : 4 ≤ n) (hq : 0 < q)
    (hcap : (n : ℝ)^(15/56 : ℝ) ≤ (q : ℝ)) (hbelow : q < 2^packetLength n)
    (hlarge : (31/32 + 4 * Real.pi) * Real.log 2 ≤ (17/1792 : ℝ) * Real.log (n : ℝ))
    (hTail : ∀ m : ℕ, volume.real (packetTailRegion m ((m : ℝ)/32)) ≤
      Real.exp (-(m : ℝ)/2048)) (s : Finset ℕ)
    (hindices : ∀ a ∈ s, a ≤ q) (hW : ResonantCenterWitnesses (packetLength n) q s) :
    (s.card : ℝ) / (q : ℝ) ≤
      Real.exp (1/2048 : ℝ) * (n : ℝ)^(-earlyGridExponent) + 2 / (q : ℝ) := by
  let m := Nat.log 2 q
  have hm : m ≤ packetLength n :=
    ((Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hq.ne').mpr hbelow).le
  have hh := early_threshold_le hn hq hcap hlarge
  calc
    _ ≤ volume.real (packetTailRegion m ((m : ℝ) - (packetLength n : ℝ)/2 - 4 * Real.pi)) +
        2 / (q : ℝ) := card_resonant_centers_div_le_tail hq hm le_rfl s hindices hW
    _ ≤ volume.real (packetTailRegion m ((m : ℝ)/32)) + 2 / (q : ℝ) := by
      exact add_le_add (volumeReal_packetTailRegion_mono hh) le_rfl
    _ ≤ _ := add_le_add ((hTail m).trans (early_exponential_le (by omega) hq hcap)) le_rfl

set_option maxHeartbeats 2500000 in
private theorem late_exponential_le {n : ℕ} (hn : 0 < n) :
    Real.exp (-(13/50 : ℝ) * (packetLength n : ℝ) * Real.log 2) ≤
      Real.exp ((13/50 : ℝ) * Real.log 2) * (n : ℝ)^(-(13/100 : ℝ)) := by
  rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr hn), ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith only [log_le_twice_succ_packetLength_mul_logTwo hn])

set_option maxHeartbeats 2500000 in
theorem card_resonant_centers_div_le_late
    {n q : ℕ} (hn : 0 < n) (hq : 0 < q) (habove : 2^packetLength n ≤ q)
    {C : ℝ} (hC : 0 ≤ C)
    (hTail : ∀ m : ℕ, volume.real (packetTailRegion m ((m : ℝ)/2 - 4 * Real.pi)) ≤
        C * Real.exp (-(13/50 : ℝ) * (m : ℝ) * Real.log 2))
    (s : Finset ℕ) (hindices : ∀ a ∈ s, a ≤ q)
    (hW : ResonantCenterWitnesses (packetLength n) q s) :
    (s.card : ℝ) / (q : ℝ) ≤
      C * (Real.exp ((13/50 : ℝ) * Real.log 2) * (n : ℝ)^(-(13/100 : ℝ))) + 2 / (q : ℝ) := by
  let L := packetLength n
  have hm : L ≤ Nat.log 2 q :=
    Nat.le_log_of_pow_le (by decide : 1 < 2) habove
  have hlevel : (L : ℝ) - (L : ℝ)/2 - 4 * Real.pi = (L : ℝ)/2 - 4 * Real.pi := by ring
  calc
    _ ≤ volume.real (packetTailRegion L ((L : ℝ)/2 - 4 * Real.pi)) + 2 / (q : ℝ) := by
      rw [← hlevel]
      exact card_resonant_centers_div_le_tail hq le_rfl hm s hindices hW
    _ ≤ _ := add_le_add
      ((hTail L).trans (mul_le_mul_of_nonneg_left (late_exponential_le hn) hC)) le_rfl

end

end PacketExteriorGrid


section


open Filter MeasureTheory
open scoped Topology

open scoped BigOperators ComplexConjugate

-- Finite Parseval construction adapted from Clrs17 in Goldbach PR 138.
set_option maxHeartbeats 2500000 in
private noncomputable def packetApproxParsevalPhase (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

set_option maxHeartbeats 2500000 in
private theorem frontierDeepParseval :
    let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (w : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (w k:ℂ)*E ((k:ℝ)*t)); ∀ n w, intervalIntegral (fun t => ‖S n w t‖^2) (0:ℝ) 1 MeasureTheory.volume = Finset.sum (Finset.range (n+1)) (fun k => (w k)^2) := by
  dsimp only
  intro n w
  let T := Finset.range (n + 1)
  let S : ℝ → ℂ := fun t => ∑ k ∈ T, (w k : ℂ) * packetApproxParsevalPhase ((k : ℝ) * t)
  let z : ℝ → ℂ := fun t => ∑ k ∈ T, ∑ j ∈ T,
    ((w k : ℂ) * (w j : ℂ)) * packetApproxParsevalPhase (((j : ℝ) - (k : ℝ)) * t)
  change intervalIntegral (fun t => ‖S t‖ ^ 2) (0 : ℝ) 1 MeasureTheory.volume = _
  have hphase_mul : ∀ x y : ℝ, packetApproxParsevalPhase (x + y) = packetApproxParsevalPhase x * packetApproxParsevalPhase y := by
    intro x y
    unfold packetApproxParsevalPhase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hphase_cont : Continuous packetApproxParsevalPhase := by
    unfold packetApproxParsevalPhase
    fun_prop
  have hphase_exp : ∀ m : ℤ, Complex.exp (2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I) = 1 := by
    intro m
    have h : 2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I =
        (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
    rw [h, Complex.exp_int_mul_two_pi_mul_I]
  have hphase_one : ∀ m : ℤ, packetApproxParsevalPhase (m : ℝ) = 1 := by
    intro m
    unfold packetApproxParsevalPhase
    have h : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) =
        2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h, hphase_exp m]
  have hphase_conj : ∀ x : ℝ, conj (packetApproxParsevalPhase x) = packetApproxParsevalPhase (-x) := by
    intro x
    unfold packetApproxParsevalPhase
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have horth : ∀ m : ℤ, intervalIntegral (fun t : ℝ => packetApproxParsevalPhase ((m : ℝ) * t))
      (0 : ℝ) 1 MeasureTheory.volume = if m = 0 then 1 else 0 := by
    intro m
    have hrewrite : intervalIntegral (fun t : ℝ => packetApproxParsevalPhase ((m : ℝ) * t))
        (0 : ℝ) 1 MeasureTheory.volume =
        ∫ t in (0 : ℝ)..1, Complex.exp ((((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) * (t : ℂ)) := by
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      unfold packetApproxParsevalPhase
      congr 1
      push_cast
      ring
    rw [hrewrite]
    by_cases hm : m = 0
    · subst hm
      simp
    · have hmr : (m : ℝ) ≠ 0 := by
        intro hzero
        exact hm (by exact_mod_cast hzero)
      have h1 : (2 * Real.pi * (m : ℝ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hmr
      have hc : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) ≠ 0 := by
        have h2 : ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) ≠ 0 := by
          simpa [Complex.ofReal_eq_zero] using h1
        exact mul_ne_zero h2 Complex.I_ne_zero
      have hval : Complex.exp ((((2 * Real.pi * (m : ℝ) : ℝ) : ℂ)) * Complex.I) = 1 := by
        have hone := hphase_one m
        simpa only [packetApproxParsevalPhase] using hone
      rw [integral_exp_mul_complex hc]
      simp [hphase_exp m, hm]
  have hint_single : ∀ (c : ℂ) (a : ℝ),
      IntervalIntegrable (fun t : ℝ => c * packetApproxParsevalPhase (a * t)) MeasureTheory.volume (0 : ℝ) 1 := by
    intro c a
    exact (continuous_const.mul (hphase_cont.comp (by fun_prop))).intervalIntegrable (0 : ℝ) 1
  have hpoint : ∀ t : ℝ, (Complex.normSq (S t) : ℂ) = z t := by
    intro t
    rw [Complex.normSq_eq_conj_mul_self]
    dsimp only [S, z]
    rw [map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro j hj
    simp only [map_mul, Complex.conj_ofReal, hphase_conj]
    have hmul : packetApproxParsevalPhase (-((k : ℝ) * t)) * packetApproxParsevalPhase ((j : ℝ) * t) =
        packetApproxParsevalPhase (((j : ℝ) - (k : ℝ)) * t) := by
      rw [← hphase_mul]
      congr 1
      ring
    calc
      ((w k : ℂ) * packetApproxParsevalPhase (-((k : ℝ) * t))) *
          ((w j : ℂ) * packetApproxParsevalPhase ((j : ℝ) * t)) =
          ((w k : ℂ) * (w j : ℂ)) *
            (packetApproxParsevalPhase (-((k : ℝ) * t)) * packetApproxParsevalPhase ((j : ℝ) * t)) := by ring
      _ = ((w k : ℂ) * (w j : ℂ)) * packetApproxParsevalPhase (((j : ℝ) - (k : ℝ)) * t) := by
        rw [hmul]
  have hint_z : IntervalIntegrable z MeasureTheory.volume (0 : ℝ) 1 := by
    dsimp only [z]
    exact (continuous_finsetSum _ (fun k _ => continuous_finsetSum _
      (fun j _ => continuous_const.mul (hphase_cont.comp (by fun_prop))))).intervalIntegrable (0 : ℝ) 1
  have hmain : intervalIntegral z (0 : ℝ) 1 MeasureTheory.volume =
      ((∑ k ∈ T, (w k) ^ 2 : ℝ) : ℂ) := by
    dsimp only [z]
    have houter (k : ℕ) (hk : k ∈ T) : IntervalIntegrable (fun t : ℝ => ∑ j ∈ T,
        ((w k : ℂ) * (w j : ℂ)) * packetApproxParsevalPhase (((j : ℝ) - (k : ℝ)) * t))
        MeasureTheory.volume (0 : ℝ) 1 := by
      exact (continuous_finsetSum _ (fun j _ => continuous_const.mul
        (hphase_cont.comp (by fun_prop)))).intervalIntegrable (0 : ℝ) 1
    rw [intervalIntegral.integral_finsetSum houter]
    have hstep : ∀ k ∈ T, intervalIntegral (fun t : ℝ => ∑ j ∈ T,
        ((w k : ℂ) * (w j : ℂ)) * packetApproxParsevalPhase (((j : ℝ) - (k : ℝ)) * t))
        (0 : ℝ) 1 MeasureTheory.volume = ∑ j ∈ T,
        ((w k : ℂ) * (w j : ℂ)) * (if ((j : ℤ) - (k : ℤ)) = 0 then 1 else 0) := by
      intro k hk
      rw [intervalIntegral.integral_finsetSum (fun j _ =>
        hint_single ((w k : ℂ) * (w j : ℂ)) (((j : ℝ) - (k : ℝ))))]
      apply Finset.sum_congr rfl
      intro j hj
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hm : ((j : ℝ) - (k : ℝ)) = (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) := by
        push_cast
        ring
      simp_rw [hm]
      rw [horth]
    calc
      (∑ k ∈ T, intervalIntegral (fun t : ℝ => ∑ j ∈ T,
          ((w k : ℂ) * (w j : ℂ)) * packetApproxParsevalPhase (((j : ℝ) - (k : ℝ)) * t))
          (0 : ℝ) 1 MeasureTheory.volume) =
          ∑ k ∈ T, ∑ j ∈ T, ((w k : ℂ) * (w j : ℂ)) *
            (if ((j : ℤ) - (k : ℤ)) = 0 then 1 else 0) := Finset.sum_congr rfl hstep
      _ = ((∑ k ∈ T, (w k) ^ 2 : ℝ) : ℂ) := by
        push_cast
        simp only [sub_eq_zero, Int.ofNat_inj]
        apply Finset.sum_congr rfl
        intro k hk
        simp [hk, pow_two]
  have hre : intervalIntegral (fun t => (z t).re) (0 : ℝ) 1 MeasureTheory.volume =
      (intervalIntegral z (0 : ℝ) 1 MeasureTheory.volume).re := by
    rw [intervalIntegral.intervalIntegral_eq_integral_uIoc,
      intervalIntegral.intervalIntegral_eq_integral_uIoc]
    simp only [show (0 : ℝ) ≤ 1 by norm_num, ite_true, one_smul]
    exact integral_re hint_z.def'
  calc
    intervalIntegral (fun t => ‖S t‖ ^ 2) (0 : ℝ) 1 MeasureTheory.volume =
        intervalIntegral (fun t => (z t).re) (0 : ℝ) 1 MeasureTheory.volume := by
      apply intervalIntegral.integral_congr
      intro t ht
      have hp := congrArg Complex.re (hpoint t)
      simpa only [Complex.ofReal_re, Complex.normSq_eq_norm_sq] using hp
    _ = (intervalIntegral z (0 : ℝ) 1 MeasureTheory.volume).re := hre
    _ = ∑ k ∈ T, (w k) ^ 2 := by rw [hmain]; exact Complex.ofReal_re _



open MeasureTheory Filter
open scoped Topology

set_option maxHeartbeats 2500000 in
private def frontierArc (n bound width : ℕ) : Set ℝ :=
  {t | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ bound ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |t - (a : ℝ) / q| ≤ (width : ℝ) / ((q : ℝ) * n)}

set_option maxHeartbeats 2500000 in
private theorem frontierArc_measurable (n bound width : ℕ) :
    MeasurableSet (frontierArc n bound width) := by
  classical
  let piece (q a : ℕ) : Set ℝ :=
    if 1 ≤ q ∧ q ≤ bound ∧ a ≤ q ∧ Nat.Coprime a q then
      {t | |t - (a : ℝ) / q| ≤ (width : ℝ) / ((q : ℝ) * n)}
    else ∅
  have hpieces : frontierArc n bound width = ⋃ q : ℕ, ⋃ a : ℕ, piece q a := by
    ext t
    simp only [frontierArc, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨q, a, hq, hB, ha, hc, ht⟩
      have hp : 1 ≤ q ∧ q ≤ bound ∧ a ≤ q ∧ Nat.Coprime a q := ⟨hq, hB, ha, hc⟩
      exact ⟨q, a, by simpa only [piece, ite_eq_left hp,
        Set.mem_ofPred_eq] using ht⟩
    · rintro ⟨q, a, ht⟩
      by_cases hp : 1 ≤ q ∧ q ≤ bound ∧ a ≤ q ∧ Nat.Coprime a q
      · exact ⟨q, a, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2,
          by simpa only [piece, ite_eq_left hp, Set.mem_ofPred_eq] using ht⟩
      · simp [piece, hp] at ht
  rw [hpieces]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
  by_cases hp : 1 ≤ q ∧ q ≤ bound ∧ a ≤ q ∧ Nat.Coprime a q
  · simp only [piece, ite_eq_left hp]
    exact (isClosed_le (continuous_abs.comp (continuous_id.sub continuous_const))
      continuous_const).measurableSet
  · simp [piece, hp]



open scoped BigOperators

set_option maxHeartbeats 2500000 in
theorem packetApproxGeometricSum_le_inv_twice_round_distance (θ : ℝ) (K : ℕ)
    (hθ : 0 < |θ - (round θ : ℝ)|) :
    ‖∑ j ∈ Finset.range K, Complex.exp (((2 * Real.pi * (j : ℝ) * θ : ℝ) : ℂ) * Complex.I)‖ ≤
      1 / (2 * |θ - (round θ : ℝ)|) := by
  let k : ℤ := round θ
  let d : ℝ := θ - (k : ℝ)
  let z : ℂ := Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I)
  have hpos : 0 < |d| := hθ
  have habs : |d| ≤ 1 / 2 := abs_sub_round θ
  have hphase : z = Complex.exp (Complex.I * ((2 * Real.pi * d : ℝ) : ℂ)) := by
    have hsplit :
        (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I) =
          Complex.I * ((2 * Real.pi * d : ℝ) : ℂ) +
            (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      dsimp [d]
      push_cast
      ring
    dsimp only [z]
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have harg : |Real.pi * d| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos, show Real.pi / 2 = Real.pi * (1 / 2) by ring]
    exact mul_le_mul_of_nonneg_left habs Real.pi_pos.le
  have hsin : 2 * |d| ≤ |Real.sin (Real.pi * d)| := calc
    _ = 2 / Real.pi * |Real.pi * d| := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      field_simp [Real.pi_pos.ne']
    _ ≤ _ := Real.mul_abs_le_abs_sin harg
  have hdenom : 4 * |d| ≤ ‖z - 1‖ := by
    rw [hphase, Complex.norm_exp_I_mul_ofReal_sub_one]
    rw [show (2 * Real.pi * d) / 2 = Real.pi * d by ring,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith only [hsin]
  have hunit : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hprod : ‖∑ j ∈ Finset.range K, z ^ j‖ * ‖z - 1‖ ≤ 2 := by
    rw [← norm_mul, geom_sum_mul]
    calc
      _ ≤ ‖z ^ K‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by norm_num [norm_pow, hunit]
  have hscaled : ‖∑ j ∈ Finset.range K, z ^ j‖ * (4 * |d|) ≤ 2 :=
    (mul_le_mul_of_nonneg_left hdenom (norm_nonneg _)).trans hprod
  have hterm (j : ℕ) :
      Complex.exp (((2 * Real.pi * (j : ℝ) * θ : ℝ) : ℂ) * Complex.I) = z^j := by
    have he : (((2 * Real.pi * (j : ℝ) * θ : ℝ) : ℂ) * Complex.I) =
      (j : ℂ) * ((((2 * Real.pi * θ : ℝ) : ℂ)) * Complex.I) := by
      push_cast
      ring
    simpa only [z, he] using Complex.exp_nat_mul
      ((((2 * Real.pi * θ : ℝ) : ℂ)) * Complex.I) j
  simp_rw [hterm]
  change ‖∑ j ∈ Finset.range K, z ^ j‖ ≤ 1 / (2 * |d|)
  apply (le_div_iff₀ (mul_pos (by norm_num) hpos)).2
  nlinarith only [hscaled]


open MeasureTheory

set_option maxHeartbeats 2500000 in
theorem goldbach_periodic_integral_mul_nat
    (g : ℝ → ℝ) (hg : Function.Periodic g 1)
    (hi : IntervalIntegrable g volume 0 1) (m : ℕ) (hm : 0 < m) :
    (∫ t in (0 : ℝ)..1, g ((m : ℝ) * t)) = ∫ t in (0 : ℝ)..1, g t := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hperiod := hg.intervalIntegral_add_zsmul_eq (m : ℤ) 0
    (fun a b => hg.intervalIntegrable₀ (by norm_num) hi a b)
  have hscaled : (∫ t in (0 : ℝ)..(m : ℝ), g t) =
      (m : ℝ) * ∫ t in (0 : ℝ)..1, g t := by
    simpa only [zsmul_eq_mul, Int.cast_natCast, mul_one, zero_add] using hperiod
  rw [intervalIntegral.integral_comp_mul_left g hmR, mul_zero, mul_one, hscaled,
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hmR, one_mul]


open Set

set_option maxHeartbeats 2500000 in
noncomputable def goldbach_round_tail (δ x : ℝ) : ℝ :=
  if δ ≤ |x - (round x : ℝ)| then 1 / |x - (round x : ℝ)| ^ 2 else 0

set_option maxHeartbeats 2500000 in
theorem goldbach_round_tail_periodic (δ : ℝ) : Function.Periodic (goldbach_round_tail δ) 1 := by
  intro x
  simp only [goldbach_round_tail, round_add_one, Int.cast_add, Int.cast_one, add_sub_add_right_eq_sub]

set_option maxHeartbeats 2500000 in
theorem goldbach_round_tail_integral (δ : ℝ) (hδ : 0 < δ) (hd : δ ≤ 1 / 2) :
    IntervalIntegrable (goldbach_round_tail δ) volume 0 1 ∧
      (∫ x in (0 : ℝ)..1, goldbach_round_tail δ x) = 2 / δ - 4 := by
  let g := goldbach_round_tail δ
  let f : ℝ → ℝ := fun x => x ^ (-2 : ℤ)
  have hr {x : ℝ} (hx : x ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2)) : round x = 0 :=
    round_eq_zero_iff.2 ⟨hx.1.le, hx.2⟩
  have hpow (x : ℝ) : f x = 1 / |x| ^ 2 := by
    simp [f, zpow_neg, sq_abs, one_div]
  have heL : (Ioo (-(1 / 2 : ℝ)) (-δ)).EqOn g f := by
    intro x hx
    have hxr : x < 1 / 2 := by linarith only [hx.2, hδ]
    have hx0 : x < 0 := by linarith only [hx.2, hδ]
    have hxd : δ ≤ |x| := by rw [abs_of_neg hx0]; linarith only [hx.2]
    rw [hpow]
    simp only [g, goldbach_round_tail, hr ⟨hx.1,hxr⟩, Int.cast_zero, sub_zero, ite_eq_left hxd]
  have heR : (Ioo δ (1 / 2 : ℝ)).EqOn g f := by
    intro x hx
    have hxl : -(1 / 2 : ℝ) < x := by linarith only [hx.1, hδ]
    have hx0 : 0 < x := by linarith only [hx.1, hδ]
    have hxd : δ ≤ |x| := by rw [abs_of_pos hx0]; exact hx.1.le
    rw [hpow]
    simp only [g, goldbach_round_tail, hr ⟨hxl,hx.2⟩, Int.cast_zero, sub_zero, ite_eq_left hxd]
  have heC : (Ioo (-δ) δ).EqOn g (fun _ : ℝ => (0 : ℝ)) := by
    intro x hx
    have hx₁ : -(1 / 2 : ℝ) < x := by linarith only [hd, hx.1]
    have hx₂ : x < (1 / 2 : ℝ) := hx.2.trans_le hd
    have hxd : |x| < δ := abs_lt.2 ⟨hx.1, hx.2⟩
    simp only [g, goldbach_round_tail, hr ⟨hx₁,hx₂⟩, Int.cast_zero, sub_zero,
      ite_eq_right hxd.not_ge]
  have hAway (l r : ℝ) (hab : l ≤ r) (h0 : (0 : ℝ) ∉ Icc l r) (he : (Ioo l r).EqOn g f) :
      IntervalIntegrable g volume l r ∧ (∫ x in l..r, g x) = l⁻¹ - r⁻¹ := by
    have hz : (0 : ℝ) ∉ uIcc l r := by simpa only [uIcc_of_le hab] using h0
    have hIf : IntervalIntegrable f volume l r :=
      intervalIntegral.intervalIntegrable_zpow (n := -2) (Or.inr hz)
    refine ⟨hIf.congr_uIoo (by simpa only [uIoo_of_le hab] using he.symm), ?_⟩
    rw [intervalIntegral.integral_congr_Ioo_of_le hab he]
    change (∫ x in l..r, x ^ (-2 : ℤ)) = _
    rw [integral_zpow (Or.inr ⟨by norm_num, hz⟩)]
    norm_num
    ring
  obtain ⟨hIL,hVL⟩ := hAway (-(1/2)) (-δ) (by linarith only [hd])
    (by intro hz; have hh := (mem_Icc.mp hz).2; linarith only [hh,hδ]) heL
  obtain ⟨hIR,hVR⟩ := hAway δ (1/2) hd
    (by intro hz; have hh := (mem_Icc.mp hz).1; linarith only [hh,hδ]) heR
  have hcent : -δ ≤ δ := by linarith only [hδ]
  have hIC : IntervalIntegrable g volume (-δ) δ :=
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume (-δ) δ).congr_uIoo
      (by simpa only [uIoo_of_le hcent] using heC.symm)
  have hVC : (∫ x in -δ..δ, g x) = 0 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hcent heC]
    exact intervalIntegral.integral_zero
  have hp := goldbach_round_tail_periodic δ
  have hiBase : IntervalIntegrable g volume (-(1/2)) (1/2) := hIL.trans (hIC.trans hIR)
  have hBaseEnd : -(1/2 : ℝ) + 1 = 1/2 := by norm_num
  have hInt : IntervalIntegrable g volume 0 1 :=
    hp.intervalIntegrable (by norm_num) (t := -(1/2 : ℝ)) (by simpa only [hBaseEnd] using hiBase) 0 1
  refine ⟨hInt, ?_⟩
  have hperiod := hp.intervalIntegral_add_eq (-(1/2 : ℝ)) 0
  change (∫ x in (0 : ℝ)..1, g x) = _
  rw [show (∫ x in (0 : ℝ)..1, g x) = ∫ x in (-(1/2 : ℝ))..(1/2), g x by
      simpa only [hBaseEnd, zero_add] using hperiod.symm,
      ← intervalIntegral.integral_add_adjacent_intervals hIL (hIC.trans hIR),
      ← intervalIntegral.integral_add_adjacent_intervals hIC hIR,
      hVL, hVC, hVR]
  norm_num [inv_neg, div_eq_mul_inv]
  ring

set_option maxHeartbeats 2500000 in
theorem goldbach_sum_Icc_one_eq_shifted_range {E : Type*} [AddCommMonoid E]
    (f : ℕ → E) (K : ℕ) :
    (∑ j ∈ Finset.Icc 1 K, f j) = ∑ j ∈ Finset.range K, f (j+1) := by
  symm
  refine Finset.sum_bij (fun j _ => j+1) ?_ ?_ ?_ ?_
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i _ j _ hij
    omega
  · intro j hj
    obtain ⟨hj₁,hj₂⟩ := Finset.mem_Icc.mp hj
    exact ⟨j-1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j _
    rfl

set_option maxHeartbeats 2500000 in
theorem goldbach_exponential_shifted_range_norm (θ : ℝ) (K : ℕ) :
    ‖∑ j ∈ Finset.range K, Complex.exp (((2 * Real.pi * ((j+1 : ℕ) : ℝ) * θ : ℝ) : ℂ) *
        Complex.I)‖ =
      ‖∑ j ∈ Finset.range K, Complex.exp (((2 * Real.pi * (j : ℝ) * θ : ℝ) : ℂ) *
        Complex.I)‖ := by
  let e : ℕ → ℂ := fun j => Complex.exp (((2 * Real.pi * (j : ℝ) * θ : ℝ) : ℂ) * Complex.I)
  have hshift (j : ℕ) : e (j+1) = e 1 * e j := by
    dsimp [e]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hunit : ‖e 1‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hs : (∑ j ∈ Finset.range K, e (j+1)) = e 1 * (∑ j ∈ Finset.range K, e j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => hshift j)
  change ‖∑ j ∈ Finset.range K, e (j+1)‖ = ‖∑ j ∈ Finset.range K, e j‖
  rw [hs, norm_mul, hunit, one_mul]

set_option maxHeartbeats 2500000 in
theorem goldbach_positive_exponential_prefix_norm (θ : ℝ) (K : ℕ) :
    ‖∑ j ∈ Finset.Icc 1 K, Complex.exp (((2 * Real.pi * (j : ℝ) * θ : ℝ) : ℂ) *
        Complex.I)‖ =
      ‖∑ j ∈ Finset.range K, Complex.exp (((2 * Real.pi * (j : ℝ) * θ : ℝ) : ℂ) *
        Complex.I)‖ := by
  rw [goldbach_sum_Icc_one_eq_shifted_range]
  exact goldbach_exponential_shifted_range_norm θ K

set_option maxHeartbeats 2500000 in
theorem goldbach_norm_weighted_prefix_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℕ → E) (w : ℕ → ℝ) (K : ℕ) (B : ℝ)
    (hw : Monotone w) (hw₀ : ∀ j, 0 ≤ w j) (hB : 0 ≤ B)
    (hprefix : ∀ n ≤ K, ‖∑ j ∈ Finset.range n, a j‖ ≤ B) :
    ‖∑ j ∈ Finset.range K, w j • a j‖ ≤ 2 * w (K-1) * B := by
  have htel (N : ℕ) :
      (∑ j ∈ Finset.range N, (w (j+1) - w j)) = w N - w 0 := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih]; ring
  have hlead :
      ‖w (K-1) • (∑ j ∈ Finset.range K, a j)‖ ≤ w (K-1) * B := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw₀ _)]
    exact mul_le_mul_of_nonneg_left (hprefix K le_rfl) (hw₀ _)
  have hrest :
      ‖∑ j ∈ Finset.range (K-1), (w (j+1) - w j) • (∑ i ∈ Finset.range (j+1), a i)‖
        ≤ (w (K-1)-w 0) * B := by
    calc
      _ ≤ ∑ j ∈ Finset.range (K-1),
          ‖(w (j+1)-w j) • (∑ i ∈ Finset.range (j+1), a i)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (K-1), (w (j+1)-w j)*B := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' : j + 1 ≤ K := by
          have := Finset.mem_range.mp hj
          omega
        have hdiff : 0 ≤ w (j+1)-w j := sub_nonneg.mpr (hw (Nat.le_succ j))
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hdiff]
        exact mul_le_mul_of_nonneg_left (hprefix (j+1) hj') hdiff
      _ = _ := by rw [← Finset.sum_mul, htel]
  rw [Finset.sum_range_by_parts]
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ w (K-1)*B + (w (K-1)-w 0)*B := by exact add_le_add hlead hrest
    _ = (2*w (K-1)-w 0)*B := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (sub_le_self _ (hw₀ 0)) hB

set_option maxHeartbeats 2500000 in
theorem goldbach_log_exponential_prefix_bound (θ B : ℝ) (K : ℕ) (hB : 0 ≤ B)
    (hprefix : ∀ n ≤ K,
      ‖∑ j ∈ Finset.range n, Complex.exp (((2 * Real.pi * (j : ℝ) * θ : ℝ) : ℂ) * Complex.I)‖ ≤ B) :
    ‖∑ j ∈ Finset.Icc 1 K,
      (Real.log (j : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * (j : ℝ) * θ : ℝ) : ℂ) * Complex.I)‖
      ≤ 2 * Real.log (K : ℝ) * B := by
  let e : ℕ → ℂ := fun j => Complex.exp (((2 * Real.pi * (j : ℝ) * θ : ℝ) : ℂ) * Complex.I)
  let w : ℕ → ℝ := fun j => Real.log ((j+1 : ℕ) : ℝ)
  have hw : Monotone w := by
    intro i j hij
    dsimp [w]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
  have hw₀ (j : ℕ) : 0 ≤ w j :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ j + 1))
  have hshifted (n : ℕ) (hn : n ≤ K) :
      ‖∑ j ∈ Finset.range n, e (j+1)‖ ≤ B := by
    calc
      _ = ‖∑ j ∈ Finset.range n, e j‖ := goldbach_exponential_shifted_range_norm θ n
      _ ≤ _ := hprefix n hn
  have hreindex :
      (∑ j ∈ Finset.Icc 1 K, (Real.log (j : ℝ) : ℂ) * e j) =
        ∑ j ∈ Finset.range K, w j • e (j+1) := by
    simpa only [w, Complex.real_smul] using
      goldbach_sum_Icc_one_eq_shifted_range (fun j => (Real.log (j : ℝ) : ℂ) * e j) K
  change ‖∑ j ∈ Finset.Icc 1 K, (Real.log (j : ℝ) : ℂ) * e j‖ ≤ _
  rw [hreindex]
  by_cases hK : K = 0
  · simp [hK]
  · have hterm : w (K-1) = Real.log (K : ℝ) := by
      dsimp [w]
      rw [Nat.sub_add_cancel (by omega : 1 ≤ K)]
    simpa only [hterm] using
      goldbach_norm_weighted_prefix_le (fun j => e (j+1)) w K B hw hw₀ hB hshifted

set_option maxHeartbeats 2500000 in
theorem goldbach_truncated_square_comparison (F : ℝ → ℝ) (hF : Continuous F)
    (A : ℝ) (hA : 0 ≤ A) (m : ℕ) (hm : 0 < m) (δ : ℝ)
    (hδ : 0 < δ) (hd : δ ≤ 1 / 2) (s : Set ℝ) (hs : MeasurableSet s)
    (hcut : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ s →
      δ ≤ |(m : ℝ) * t - (round ((m : ℝ) * t) : ℝ)|)
    (hpoint : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ s →
      F t ≤ A * (1 / |(m : ℝ) * t - (round ((m : ℝ) * t) : ℝ)| ^ 2)) :
    (∫ t in (0 : ℝ)..1, s.indicator F t) ≤ A * (2/δ - 4) := by
  let g := goldbach_round_tail δ
  have hi : IntervalIntegrable F volume 0 1 := hF.intervalIntegrable 0 1
  have hiind : IntervalIntegrable (s.indicator F) volume 0 1 := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hi).indicator hs
  obtain ⟨hiUnit, hvalue⟩ := goldbach_round_tail_integral δ hδ hd
  have hp := goldbach_round_tail_periodic δ
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hiWide : IntervalIntegrable g volume 0 (m : ℝ) :=
    hp.intervalIntegrable₀ one_ne_zero hiUnit 0 (m : ℝ)
  have hiScaled : IntervalIntegrable (fun t => g ((m : ℝ) * t)) volume 0 1 := by
    simpa only [zero_div, div_self hmR] using hiWide.comp_mul_left (c := (m : ℝ))
  have hnonneg (t : ℝ) : 0 ≤ g t := by dsimp [g, goldbach_round_tail]; split <;> positivity
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, A * g ((m : ℝ)*t) := by
      apply intervalIntegral.integral_mono_on zero_le_one hiind (hiScaled.const_mul A)
      intro t ht
      by_cases hb : t ∈ s
      · rw [indicator_of_mem hb]
        dsimp [g]
        rw [goldbach_round_tail, ite_eq_left (hcut t ht hb)]
        exact hpoint t ht hb
      · rw [indicator_of_notMem hb]
        exact mul_nonneg hA (hnonneg _)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        goldbach_periodic_integral_mul_nat g hp hiUnit m hm, hvalue]

set_option maxHeartbeats 2500000 in
theorem goldbach_geometric_tail_l2 (K m : ℕ) (hm : 0 < m) (δ : ℝ)
    (hδ : 0 < δ) (hd : δ ≤ 1 / 2) (s : Set ℝ) (hs : MeasurableSet s)
    (hcut : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ s →
      δ ≤ |(m : ℝ) * t - (round ((m : ℝ) * t) : ℝ)|) :
    (∫ t in (0 : ℝ)..1, s.indicator (fun t =>
      ‖∑ j ∈ Finset.range K,
        Complex.exp (((2 * Real.pi * (j : ℝ) * ((m : ℝ) * t) : ℝ) : ℂ) * Complex.I)‖ ^ 2) t)
      ≤ 1 / (2 * δ) := by
  let F : ℝ → ℝ := fun t =>
    ‖∑ j ∈ Finset.range K,
      Complex.exp (((2 * Real.pi * (j : ℝ) * ((m : ℝ) * t) : ℝ) : ℂ) * Complex.I)‖ ^ 2
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hI : (∫ t in (0 : ℝ)..1, s.indicator F t) ≤ (1/4 : ℝ) * (2/δ - 4) := by
    apply goldbach_truncated_square_comparison F hF (1/4) (by norm_num) m hm δ hδ hd s hs hcut
    intro t ht hb
    have hpos := hδ.trans_le (hcut t ht hb)
    have hgeo := packetApproxGeometricSum_le_inv_twice_round_distance ((m : ℝ)*t) K hpos
    let d : ℝ := |(m : ℝ)*t - (round ((m : ℝ)*t) : ℝ)|
    have hn : 0 < d := hpos
    calc
      _ ≤ (1 / (2 * d)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hgeo 2
      _ = (1/4 : ℝ) * (1 / d^2) := by
        field_simp [hn.ne']
        ring
  change (∫ t in (0 : ℝ)..1, s.indicator F t) ≤ _
  have hEq : (1/4 : ℝ) * (2/δ - 4) = 1/(2*δ) - 1 := by
    field_simp [hδ.ne']
    ring
  rw [hEq] at hI
  linarith only [hI]

set_option maxHeartbeats 2500000 in
theorem goldbach_positive_exponential_tail_l2 (K m : ℕ) (hm : 0 < m) (δ : ℝ)
    (hδ : 0 < δ) (hd : δ ≤ 1 / 2) (s : Set ℝ) (hs : MeasurableSet s)
    (hcut : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ s →
      δ ≤ |(m : ℝ) * t - (round ((m : ℝ) * t) : ℝ)|) :
    (∫ t in (0 : ℝ)..1, s.indicator (fun t =>
      ‖∑ j ∈ Finset.Icc 1 K,
        Complex.exp (((2 * Real.pi * (j : ℝ) * ((m : ℝ) * t) : ℝ) : ℂ) * Complex.I)‖ ^ 2) t)
      ≤ 1 / (2 * δ) := by
  simp_rw [goldbach_positive_exponential_prefix_norm]
  exact goldbach_geometric_tail_l2 K m hm δ hδ hd s hs hcut

set_option maxHeartbeats 2500000 in
theorem goldbach_log_exponential_tail_l2 (K m : ℕ) (hm : 0 < m) (δ : ℝ)
    (hδ : 0 < δ) (hd : δ ≤ 1 / 2) (s : Set ℝ) (hs : MeasurableSet s)
    (hcut : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ s →
      δ ≤ |(m : ℝ) * t - (round ((m : ℝ) * t) : ℝ)|) :
    (∫ t in (0 : ℝ)..1, s.indicator (fun t =>
      ‖∑ j ∈ Finset.Icc 1 K, (Real.log (j : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (j : ℝ) * ((m : ℝ) * t) : ℝ) : ℂ) * Complex.I)‖ ^ 2) t)
      ≤ 2 * Real.log (K : ℝ)^2 / δ := by
  let F : ℝ → ℝ := fun t =>
    ‖∑ j ∈ Finset.Icc 1 K, (Real.log (j : ℝ) : ℂ) *
      Complex.exp (((2 * Real.pi * (j : ℝ) * ((m : ℝ) * t) : ℝ) : ℂ) * Complex.I)‖ ^ 2
  let A : ℝ := Real.log (K : ℝ)^2
  have hA : 0 ≤ A := sq_nonneg _
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hI : (∫ t in (0 : ℝ)..1, s.indicator F t) ≤ A * (2/δ - 4) := by
    apply goldbach_truncated_square_comparison F hF A hA m hm δ hδ hd s hs hcut
    intro t ht hb
    have hpos := hδ.trans_le (hcut t ht hb)
    let d : ℝ := |(m : ℝ)*t - (round ((m : ℝ)*t) : ℝ)|
    have hn : 0 < d := hpos
    have hgeo := goldbach_log_exponential_prefix_bound ((m : ℝ)*t) (1/(2*d)) K
      (by positivity) (fun n _ => packetApproxGeometricSum_le_inv_twice_round_distance ((m : ℝ)*t) n hpos)
    have hEq : 2 * Real.log (K : ℝ) * (1/(2*d)) = Real.log (K : ℝ)/d := by
      field_simp [hn.ne']
    rw [hEq] at hgeo
    calc
      _ ≤ (Real.log (K : ℝ)/d)^2 := pow_le_pow_left₀ (norm_nonneg _) hgeo 2
      _ = A * (1/d^2) := by dsimp [A]; rw [div_pow,one_div,div_eq_mul_inv]
  change (∫ t in (0 : ℝ)..1, s.indicator F t) ≤ _
  calc
    _ ≤ A * (2/δ - 4) := hI
    _ ≤ A * (2/δ) := mul_le_mul_of_nonneg_left (sub_le_self _ (by norm_num)) hA
    _ = _ := by dsimp [A]; ring

section

open scoped BigOperators

namespace GoldbachVaughan

set_option maxHeartbeats 2500000 in
theorem truncated_dirichlet_sum_reindex {R : Type*} [CommSemiring R]
    (n : ℕ) (a b h : ℕ → R) :
    (∑ k ∈ Finset.range (n+1), (∑ p ∈ k.divisorsAntidiagonal, a p.1 * b p.2) * h k) =
      ∑ d ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 (n / d), a d * b j * h (d * j) := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_sigma' (Finset.range (n+1)) Nat.divisorsAntidiagonal
    (fun k p => a p.1 * b p.2 * h k)]
  rw [Finset.sum_sigma' (Finset.Icc 1 n) (fun d => Finset.Icc 1 (n / d))
    (fun d j => a d * b j * h (d * j))]
  refine Finset.sum_bij' (fun x _ => ⟨x.2.1, x.2.2⟩)
    (fun y _ => ⟨y.1 * y.2, (y.1, y.2)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, ⟨d, j⟩⟩ hx
    obtain ⟨hk, hp⟩ := Finset.mem_sigma.mp hx
    change k ∈ Finset.range (n+1) at hk
    change (d, j) ∈ k.divisorsAntidiagonal at hp
    obtain ⟨hprod, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    have hle : k ≤ n := by
      have := Finset.mem_range.mp hk
      omega
    have hd : 0 < d := Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp)
    have hj : 0 < j := Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp)
    have hdle : d ≤ n := (Nat.le_mul_of_pos_right d hj).trans (hprod ▸ hle)
    have hjle : j ≤ n / d := (Nat.le_div_iff_mul_le hd).2 (by simpa [Nat.mul_comm, hprod] using hle)
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd, hdle⟩, Finset.mem_Icc.mpr ⟨hj, hjle⟩⟩
  · rintro ⟨d, j⟩ hy
    obtain ⟨hd, hj⟩ := Finset.mem_sigma.mp hy
    change d ∈ Finset.Icc 1 n at hd
    change j ∈ Finset.Icc 1 (n/d) at hj
    obtain ⟨hdpos, _⟩ := Finset.mem_Icc.mp hd
    obtain ⟨hjpos, hjle⟩ := Finset.mem_Icc.mp hj
    have hle : d * j ≤ n := by
      simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hdpos).1 hjle
    exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (show d*j < n+1 by omega),
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, (Nat.mul_pos hdpos hjpos).ne'⟩⟩
  · rintro ⟨k, ⟨d, j⟩⟩ hx
    have hprod := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hx).2).1
    change d*j = k at hprod
    subst k
    rfl
  · rintro ⟨d, j⟩ _
    rfl
  · rintro ⟨k, ⟨d, j⟩⟩ hx
    have hprod := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hx).2).1
    simp [hprod]

end GoldbachVaughan

open ArithmeticFunction

namespace GoldbachVaughan

set_option maxHeartbeats 2500000 in
theorem finite_dirichlet_exponential (n U : ℕ) (a b : ArithmeticFunction ℝ)
    (t : ℝ) (E : ℝ → ℂ) (ha : ∀ d > U, a d = 0) :
    (∑ k ∈ Finset.range (n+1), ((a*b) k : ℂ) * E ((k : ℝ)*t)) =
      ∑ d ∈ Finset.Icc 1 U, (a d : ℂ) *
        ∑ j ∈ Finset.Icc 1 (n/d), (b j : ℂ) * E ((j : ℝ)*((d : ℝ)*t)) := by
  let F := fun d : ℕ => (a d : ℂ) *
    ∑ j ∈ Finset.Icc 1 (n/d), (b j : ℂ) * E ((j : ℝ)*((d : ℝ)*t))
  calc
    _ = ∑ d ∈ Finset.Icc 1 n, F d := by
      simp only [ArithmeticFunction.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
      rw [truncated_dirichlet_sum_reindex n (fun d => (a d : ℂ)) (fun j => (b j : ℂ))
        (fun k => E ((k : ℝ)*t))]
      apply Finset.sum_congr rfl
      intro d _
      dsimp [F]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      push_cast
      rw [show (d : ℝ) * (j : ℝ) * t = (j : ℝ) * ((d : ℝ)*t) by ring]
      ring
    _ = ∑ d ∈ Finset.Icc 1 (max n U), F d := by
      apply Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_left _ _))
      intro d hd hdn
      have hd₀ := (Finset.mem_Icc.mp hd).1
      have hd₁ : n < d := by
        by_contra! hp
        exact hdn (Finset.mem_Icc.mpr ⟨hd₀, hp⟩)
      simp [F, Nat.div_eq_of_lt hd₁]
    _ = _ := by
      symm
      apply Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_right _ _))
      intro d hd hdU
      have hd₀ := (Finset.mem_Icc.mp hd).1
      have hd₁ : U < d := by
        by_contra! hp
        exact hdU (Finset.mem_Icc.mpr ⟨hd₀, hp⟩)
      simp [ha d hd₁]

end GoldbachVaughan
end

section

open ArithmeticFunction
open scoped BigOperators ArithmeticFunction zeta Moebius

namespace GoldbachVaughan

set_option maxHeartbeats 2500000 in
noncomputable def low (U : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun m => if m ≤ U then f m else 0, by simp⟩

set_option maxHeartbeats 2500000 in
noncomputable def high (U : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun m => if U < m then f m else 0, by simp⟩

set_option maxHeartbeats 2500000 in
private theorem low_add_high (U : ℕ) (f : ArithmeticFunction ℝ) :
    low U f + high U f = f := by
  ext m
  change (if m ≤ U then f m else 0) + (if U < m then f m else 0) = f m
  by_cases h : m ≤ U
  · simp [h, not_lt_of_ge h]
  · simp [h, lt_of_not_ge h]

set_option maxHeartbeats 2500000 in
theorem vaughan_identity (U : ℕ) :
    (Λ : ArithmeticFunction ℝ) =
      low U Λ + low U (μ : ArithmeticFunction ℝ) * ArithmeticFunction.log -
        low U (μ : ArithmeticFunction ℝ) * low U Λ * (ζ : ArithmeticFunction ℝ) +
        high U (μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ) * high U Λ := by
  have hμ : (low U (μ : ArithmeticFunction ℝ) + high U (μ : ArithmeticFunction ℝ)) *
      (ζ : ArithmeticFunction ℝ) = 1 := by
    rw [low_add_high, coe_moebius_mul_coe_zeta]
  have hlog : (ζ : ArithmeticFunction ℝ) * (low U Λ + high U Λ) =
      ArithmeticFunction.log := by
    rw [low_add_high, zeta_mul_vonMangoldt]
  calc
    _ = low U Λ + high U Λ := (low_add_high U Λ).symm
    _ = low U Λ + (low U (μ : ArithmeticFunction ℝ) + high U (μ : ArithmeticFunction ℝ)) *
        (ζ : ArithmeticFunction ℝ) * high U Λ := by rw [hμ, one_mul]
    _ = _ := by rw [← hlog]; ring

set_option maxHeartbeats 2500000 in
theorem typeII_coefficient (U m : ℕ) :
    (high U (μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ) * high U Λ) m =
      ∑ a ∈ m.divisors.filter (fun a => U < a ∧ U < m / a),
        (∑ d ∈ a.divisors.filter (fun d => U < d), (μ d : ℝ)) * Λ (m / a) := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b =>
      (high U (μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) a * high U Λ b),
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a ha
  have hcoef : (high U (μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) a =
      ∑ d ∈ a.divisors.filter (fun d => U < d), (μ d : ℝ) := by
    simp only [coe_mul_zeta_apply, Finset.sum_filter]
    rfl
  rw [hcoef]
  by_cases hlarge : U < m / a
  · by_cases haLarge : U < a
    · simp [high, hlarge, haLarge]
    · have hzero : (∑ d ∈ a.divisors.filter (fun d => U < d), (μ d : ℝ)) = 0 := by
        apply Finset.sum_eq_zero
        intro d hd
        obtain ⟨hdv, hdU⟩ := Finset.mem_filter.mp hd
        have hdA : d ≤ a := Nat.divisor_le hdv
        omega
      simp [hzero, haLarge]
  · simp [high, hlarge]


set_option maxHeartbeats 2500000 in
theorem typeI_coeff_zero_above_square (U m : ℕ) (hm : U^2 < m) :
    (low U (μ : ArithmeticFunction ℝ) * low U Λ) m = 0 := by
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro x hx
  have hprod := (Nat.mem_divisorsAntidiagonal.mp hx).1
  by_cases hleft : x.1 ≤ U
  · have hright : ¬ x.2 ≤ U := by
      intro hright
      have hmul := Nat.mul_le_mul hleft hright
      rw [hprod, ← pow_two] at hmul
      exact (not_le_of_gt hm) hmul
    simp [low, hright]
  · simp [low, hleft]

set_option maxHeartbeats 2500000 in
theorem typeI_coeff_abs_le_log (U m : ℕ) :
    |(low U (μ : ArithmeticFunction ℝ) * low U Λ) m| ≤ Real.log (m : ℝ) := by
  rw [mul_comm, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b =>
      low U Λ a * low U (μ : ArithmeticFunction ℝ) b), ← vonMangoldt_sum]
  calc
    _ ≤ ∑ a ∈ m.divisors, |low U Λ a * low U (μ : ArithmeticFunction ℝ) (m / a)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro a _
      have hΛ : |low U Λ a| ≤ Λ a := by
        by_cases h : a ≤ U
        · simp [low, h, abs_of_nonneg vonMangoldt_nonneg]
        · simp [low, h, vonMangoldt_nonneg]
      have hμ : |low U (μ : ArithmeticFunction ℝ) (m / a)| ≤ 1 := by
        by_cases h : m / a ≤ U
        · have hh : |((μ (m / a) : ℤ) : ℝ)| ≤ 1 := by
            exact_mod_cast abs_moebius_le_one (n := m / a)
          simpa [low, h] using hh
        · simp [low, h]
      rw [abs_mul]
      simpa only [mul_one] using
        mul_le_mul hΛ hμ (abs_nonneg _) vonMangoldt_nonneg

end GoldbachVaughan

open ArithmeticFunction
open scoped BigOperators ArithmeticFunction zeta Moebius

namespace GoldbachVaughan

set_option maxHeartbeats 2500000 in
noncomputable def exponentialSum (n : ℕ) (w : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (n+1), (w k : ℂ) * Complex.exp (((2*Real.pi*((k:ℝ)*t):ℝ):ℂ)*Complex.I)

set_option maxHeartbeats 2500000 in
theorem exponentialSum_continuous (n : ℕ) (w : ℕ → ℝ) : Continuous (exponentialSum n w) := by
  unfold exponentialSum
  fun_prop

set_option maxHeartbeats 2500000 in
theorem exponential_vaughan_difference (n U : ℕ) (t : ℝ) :
    exponentialSum n Λ t -
      exponentialSum n (fun m =>
        ∑ a ∈ m.divisors.filter (fun a => U < a ∧ U < m / a),
          (∑ d ∈ a.divisors.filter (fun d => U < d), (μ d : ℝ)) * Λ (m / a)) t =
      exponentialSum n (low U Λ) t +
        exponentialSum n (fun k => (low U (μ : ArithmeticFunction ℝ) * ArithmeticFunction.log) k) t -
        exponentialSum n (fun k => (low U (μ : ArithmeticFunction ℝ) * low U Λ * (ζ : ArithmeticFunction ℝ)) k) t := by
  simp only [exponentialSum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have hk := congrArg (fun f : ArithmeticFunction ℝ => f k) (vaughan_identity U)
  change Λ k = low U Λ k + (low U (μ : ArithmeticFunction ℝ) * ArithmeticFunction.log) k -
    (low U (μ : ArithmeticFunction ℝ) * low U Λ * (ζ : ArithmeticFunction ℝ)) k +
    (high U (μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ) * high U Λ) k at hk
  rw [typeII_coefficient] at hk
  rw [hk]
  push_cast
  ring

end GoldbachVaughan
end


open MeasureTheory

set_option maxHeartbeats 2500000 in
private theorem frontierRestrictedL2Sum {ι : Type*} (t : Finset ι) (s : Set ℝ)
    (f : ι → ℝ → ℂ) (hf : ∀ i ∈ t, Continuous (f i)) :
    (∫ x in s ∩ Set.Ioc (0 : ℝ) 1, ‖∑ i ∈ t, f i x‖ ^ 2) ≤
      (t.card : ℝ) * ∑ i ∈ t, ∫ x in s ∩ Set.Ioc (0 : ℝ) 1, ‖f i x‖ ^ 2 := by
  let ν := volume.restrict (s ∩ Set.Ioc (0 : ℝ) 1)
  have integrableEach (i : ι) (hi : i ∈ t) : Integrable (fun x => ‖f i x‖ ^ 2) ν :=
    (((hf i hi).norm.pow 2).intervalIntegrable (0 : ℝ) 1).1.mono_set Set.inter_subset_right
  have continuousSum : Continuous (fun x => ∑ i ∈ t, f i x) := continuous_finsetSum _ hf
  have integrableSum : Integrable (fun x => ‖∑ i ∈ t, f i x‖ ^ 2) ν :=
    ((continuousSum.norm.pow 2).intervalIntegrable (0 : ℝ) 1).1.mono_set Set.inter_subset_right
  have integrableMajorant :
      Integrable (fun x => (t.card : ℝ) * ∑ i ∈ t, ‖f i x‖ ^ 2) ν :=
    (integrable_finsetSum t integrableEach).const_mul _
  have pointwise (x : ℝ) :
      ‖∑ i ∈ t, f i x‖ ^ 2 ≤ (t.card : ℝ) * ∑ i ∈ t, ‖f i x‖ ^ 2 := by
    calc
      _ ≤ (∑ i ∈ t, ‖f i x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ _ := by
        simpa [Finset.sum_const, nsmul_eq_mul] using
          Finset.sum_mul_sq_le_sq_mul_sq t (fun _ : ι => (1 : ℝ)) (fun i => ‖f i x‖)
  change (∫ x, ‖∑ i ∈ t, f i x‖ ^ 2 ∂ν) ≤ (t.card : ℝ) * ∑ i ∈ t, ∫ x, ‖f i x‖ ^ 2 ∂ν
  calc
    _ ≤ ∫ x, (t.card : ℝ) * ∑ i ∈ t, ‖f i x‖ ^ 2 ∂ν :=
      integral_mono integrableSum integrableMajorant pointwise
    _ = _ := by rw [integral_const_mul, integral_finsetSum t integrableEach]

set_option maxHeartbeats 2500000 in
private theorem frontierRestrictedL2SumOfUniform {ι : Type*} (t : Finset ι) (s : Set ℝ)
    (f : ι → ℝ → ℂ) (hf : ∀ i ∈ t, Continuous (f i)) (K : ℝ)
    (hK : ∀ i ∈ t, (∫ x in s ∩ Set.Ioc (0 : ℝ) 1, ‖f i x‖ ^ 2) ≤ K) :
    (∫ x in s ∩ Set.Ioc (0 : ℝ) 1, ‖∑ i ∈ t, f i x‖ ^ 2) ≤ (t.card : ℝ) ^ 2 * K := by
  refine (frontierRestrictedL2Sum t s f hf).trans ?_
  calc
    _ ≤ (t.card : ℝ) * ∑ i ∈ t, K :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hK) (Nat.cast_nonneg _)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, pow_two, mul_assoc]

namespace GoldbachVaughan

set_option maxHeartbeats 2500000 in
theorem weighted_restricted_energy
    (U : ℕ) (s : Set ℝ) (w : ℕ → ℝ) (g : ℕ → ℝ → ℂ) (A B : ℝ)
    (_hA : 0 ≤ A) (hB : 0 ≤ B)
    (hw : ∀ d ∈ Finset.Icc 1 U, |w d| ≤ A)
    (hg : ∀ d ∈ Finset.Icc 1 U, Continuous (g d))
    (hbound : ∀ d ∈ Finset.Icc 1 U,
      (∫ t in s ∩ Set.Ioc (0 : ℝ) 1, ‖g d t‖ ^ 2) ≤ B) :
    (∫ t in s ∩ Set.Ioc (0 : ℝ) 1, ‖∑ d ∈ Finset.Icc 1 U, (w d : ℂ) * g d t‖ ^ 2)
      ≤ (U : ℝ)^2 * (A^2*B) := by
  have hcard : (Finset.Icc 1 U).card = U := by
    simp
  have hsbound : ∀ d ∈ Finset.Icc 1 U, (∫ t in s ∩ Set.Ioc (0 : ℝ) 1,
      ‖(w d : ℂ) * g d t‖^2) ≤ A^2*B := by
    intro d hd
    have heq : (fun t => ‖(w d : ℂ) * g d t‖ ^ 2) =
        fun t => |w d|^2 * ‖g d t‖^2 := by
      ext t
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    rw [heq, integral_const_mul]
    calc
      _ ≤ |w d|^2 * B := mul_le_mul_of_nonneg_left (hbound d hd) (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (hw d hd) 2) hB
  simpa only [hcard] using frontierRestrictedL2SumOfUniform (Finset.Icc 1 U) s
    (fun d t => (w d : ℂ) * g d t) (fun d hd => continuous_const.mul (hg d hd))
    (A^2*B) hsbound

set_option maxHeartbeats 2500000 in
theorem restricted_energy_sub_three (s : Set ℝ) (a b c : ℝ → ℂ)
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    (∫ t in s ∩ Set.Ioc (0 : ℝ) 1, ‖a t + b t - c t‖^2) ≤
      3 * ((∫ t in s ∩ Set.Ioc (0 : ℝ) 1, ‖a t‖^2) +
           (∫ t in s ∩ Set.Ioc (0 : ℝ) 1, ‖b t‖^2) +
           (∫ t in s ∩ Set.Ioc (0 : ℝ) 1, ‖c t‖^2)) := by
  let ν := volume.restrict (s ∩ Set.Ioc (0 : ℝ) 1)
  have hi (f : ℝ → ℂ) (hf : Continuous f) : Integrable (fun x => ‖f x‖^2) ν :=
    ((hf.norm.pow 2).intervalIntegrable (0 : ℝ) 1).1.mono_set Set.inter_subset_right
  calc
    _ ≤ ∫ t, (3:ℝ) * (‖a t‖^2 + ‖b t‖^2 + ‖c t‖^2) ∂ν := by
      refine integral_mono (hi _ ((ha.add hb).sub hc)) (((hi a ha).add (hi b hb)).add (hi c hc) |>.const_mul 3) ?_
      intro t
      have ht := (norm_sub_le (a t + b t) (c t)).trans
        (add_le_add (norm_add_le (a t) (b t)) le_rfl)
      refine (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans ?_
      nlinarith only [sq_nonneg (‖a t‖ - ‖b t‖), sq_nonneg (‖a t‖ - ‖c t‖),
        sq_nonneg (‖b t‖ - ‖c t‖)]
    _ = _ := by
      rw [integral_const_mul]
      congr 1
      exact (integral_add ((hi a ha).add (hi b hb)) (hi c hc)).trans (by
        exact congrArg (fun z : ℝ => z + ∫ t, ‖c t‖^2 ∂ν) (integral_add (hi a ha) (hi b hb)))

set_option maxHeartbeats 2500000 in
theorem type1_cutoff_energy_scale {x : ℝ} {U : ℕ} (hx : 0 < x)
    (hU : (U : ℝ)^2 ≤ x^(1/8 : ℝ)) :
    (((U^2 : ℕ) : ℝ)^2) * x^(2/3 : ℝ) ≤ x^(11/12 : ℝ) := by
  push_cast
  calc
    _ ≤ (x^(1/8 : ℝ))^2 * x^(2/3 : ℝ) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hU 2) (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_add hx]
      norm_num

end GoldbachVaughan

section
open MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction zeta Moebius

namespace GoldbachVaughan

set_option maxHeartbeats 2500000 in
theorem type1_convolution_energies (n U : ℕ) (hn : 1 ≤ n) (hUn : U^2 ≤ n)
    (s : Set ℝ) (hs : MeasurableSet s) (δ : ℝ) (hδ : 0 < δ) (hδhalf : δ ≤ 1/2)
    (hcut : ∀ d ∈ Finset.Icc 1 (U^2), ∀ t ∈ Set.Icc (0:ℝ) 1, t ∈ s →
      δ ≤ |(d : ℝ)*t - (round ((d : ℝ)*t) : ℝ)|)
    (hδInv : 1/(2*δ) = (n : ℝ)^(2/3 : ℝ))
    (hscale : (((U^2 : ℕ) : ℝ)^2) * (n : ℝ)^(2/3 : ℝ) ≤ (n : ℝ)^(11/12 : ℝ)) :
    let B := (n : ℝ)^(11/12 : ℝ) * (Real.log (n : ℝ))^2
    (∫ t in s ∩ Set.Ioc (0:ℝ) 1,
        ‖exponentialSum n (fun k => (low U (μ : ArithmeticFunction ℝ) * ArithmeticFunction.log) k) t‖^2)
      ≤ 4 * B ∧
    (∫ t in s ∩ Set.Ioc (0:ℝ) 1,
        ‖exponentialSum n (fun k => (low U (μ : ArithmeticFunction ℝ) * low U Λ *
          (ζ : ArithmeticFunction ℝ)) k) t‖^2) ≤ B := by
  intro B
  let P := fun d j : ℕ => fun t : ℝ =>
    Complex.exp (((2 * Real.pi * (j : ℝ) * ((d : ℝ) * t) : ℝ) : ℂ) * Complex.I)
  let M := fun d t => ∑ j ∈ Finset.Icc 1 (n/d), (Real.log (j : ℝ) : ℂ) * P d j t
  let Z := fun d t => ∑ j ∈ Finset.Icc 1 (n/d), P d j t
  have hmCont (d : ℕ) : Continuous (M d) := by dsimp [M,P]; fun_prop
  have hzCont (d : ℕ) : Continuous (Z d) := by dsimp [Z,P]; fun_prop
  have hnn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnn
  have logTrunc (d : ℕ) : 0 ≤ Real.log ((n/d : ℕ) : ℝ) ∧
      Real.log ((n/d : ℕ) : ℝ) ≤ Real.log (n : ℝ) := by
    by_cases hh : n/d = 0
    · simp [hh, hnlog]
    · have hp : 1 ≤ n/d := Nat.pos_of_ne_zero hh
      have hp' : (1 : ℝ) ≤ ((n/d : ℕ) : ℝ) := by exact_mod_cast hp
      exact ⟨Real.log_nonneg hp', Real.log_le_log (by positivity) (by exact_mod_cast Nat.div_le_self n d)⟩
  have hM (d : ℕ) (hd : d ∈ Finset.Icc 1 (U^2)) :
      (∫ t in s ∩ Set.Ioc (0:ℝ) 1, ‖M d t‖^2) ≤
        4 * (Real.log (n : ℝ))^2 * (n : ℝ)^(2/3 : ℝ) := by
    have h := goldbach_log_exponential_tail_l2 (n/d) d (Finset.mem_Icc.mp hd).1
      δ hδ hδhalf s hs (hcut d hd)
    rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator hs, Set.inter_comm] at h
    refine h.trans ?_
    calc
      _ ≤ 2 * (Real.log (n : ℝ))^2 / δ :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (logTrunc d).1 (logTrunc d).2 2)
            (by norm_num)) hδ.le
      _ = _ := by rw [← hδInv]; field_simp; ring
  have hZ (d : ℕ) (hd : d ∈ Finset.Icc 1 (U^2)) :
      (∫ t in s ∩ Set.Ioc (0:ℝ) 1, ‖Z d t‖^2) ≤ (n : ℝ)^(2/3 : ℝ) := by
    have h := goldbach_positive_exponential_tail_l2 (n/d) d (Finset.mem_Icc.mp hd).1
      δ hδ hδhalf s hs (hcut d hd)
    rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator hs, Set.inter_comm, hδInv] at h
    exact h
  have hUle : U ≤ U^2 := by nlinarith
  have hMoeZero (d : ℕ) (hd : U^2 < d) : low U (μ : ArithmeticFunction ℝ) d = 0 := by
    simp [low, not_le_of_gt (hUle.trans_lt hd)]
  have hMoeAbs (d : ℕ) : |low U (μ : ArithmeticFunction ℝ) d| ≤ 1 := by
    by_cases hd : d ≤ U
    · have h : |((μ d : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := d)
      simpa [low, hd] using h
    · simp [low, hd]
  have hEqM : exponentialSum n (fun k => (low U (μ : ArithmeticFunction ℝ) * ArithmeticFunction.log) k) =
      fun t => ∑ d ∈ Finset.Icc 1 (U^2), (low U (μ : ArithmeticFunction ℝ) d : ℂ) * M d t := by
    funext t
    simpa only [exponentialSum, M, P, ArithmeticFunction.log_apply, mul_assoc] using
      finite_dirichlet_exponential n (U^2) (low U (μ : ArithmeticFunction ℝ))
        ArithmeticFunction.log t
        (fun x => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)) hMoeZero
  have hEqZ : exponentialSum n (fun k => (low U (μ : ArithmeticFunction ℝ) * low U Λ *
      (ζ : ArithmeticFunction ℝ)) k) = fun t => ∑ d ∈ Finset.Icc 1 (U^2),
        ((low U (μ : ArithmeticFunction ℝ) * low U Λ) d : ℂ) * Z d t := by
    funext t
    unfold exponentialSum
    rw [finite_dirichlet_exponential n (U^2) (low U (μ : ArithmeticFunction ℝ) * low U Λ)
      (ζ : ArithmeticFunction ℝ) t
      (fun x => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)) (typeI_coeff_zero_above_square U)]
    apply Finset.sum_congr rfl
    intro d _
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hj₀ : j ≠ 0 := (show 0 < j from (Finset.mem_Icc.mp hj).1).ne'
    simp [P, mul_assoc, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hj₀]
  constructor
  · have h := weighted_restricted_energy (U^2) s (low U (μ : ArithmeticFunction ℝ)) M
      1 (4 * (Real.log (n : ℝ))^2 * (n : ℝ)^(2/3 : ℝ)) (by norm_num) (by positivity)
      (fun d _ => hMoeAbs d) (fun d _ => hmCont d) hM
    rw [hEqM]
    refine h.trans ?_
    dsimp [B]
    calc
      _ = (4 * (Real.log (n : ℝ))^2) * ((((U^2 : ℕ) : ℝ)^2) * (n : ℝ)^(2/3 : ℝ)) := by ring
      _ ≤ _ := by
        simpa only [mul_assoc, mul_left_comm, mul_comm] using
          mul_le_mul_of_nonneg_left hscale (by positivity : 0 ≤ 4 * (Real.log (n : ℝ))^2)
  · have hcoeff (d : ℕ) (hd : d ∈ Finset.Icc 1 (U^2)) :
          |(low U (μ : ArithmeticFunction ℝ) * low U Λ) d| ≤ Real.log (n : ℝ) := by
      have hd₀ : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
      have hdn : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).2.trans hUn
      exact (typeI_coeff_abs_le_log U d).trans (Real.log_le_log hd₀ hdn)
    have h := weighted_restricted_energy (U^2) s
      (fun k => (low U (μ : ArithmeticFunction ℝ) * low U Λ) k) Z
      (Real.log (n : ℝ)) ((n : ℝ)^(2/3 : ℝ)) hnlog (by positivity)
      hcoeff (fun d _ => hzCont d) hZ
    rw [hEqZ]
    refine h.trans ?_
    dsimp [B]
    calc
      _ = (((U^2 : ℕ) : ℝ)^2 * (n : ℝ)^(2/3 : ℝ)) * (Real.log (n : ℝ))^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hscale (sq_nonneg _)

end GoldbachVaughan
end


namespace GoldbachVaughan

set_option maxHeartbeats 2500000 in
theorem deep_arc_nearest_integer_distance
    (n H Q₁ m : ℕ) (t : ℝ) (hn : 0 < n) (hm : 0 < m) (hlimit : m ≤ Q₁)
    (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hdeep : ¬ ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q₁ ∧ a ≤ q ∧ Nat.Coprime a q ∧
      |t - (a : ℝ) / (q : ℝ)| ≤ (H : ℝ) / ((q : ℝ) * (n : ℝ))) :
    (H : ℝ) / n < |(m : ℝ) * t - (round ((m : ℝ) * t) : ℝ)| := by
  let x : ℝ := (m : ℝ) * t
  let z : ℤ := round x
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hx₀ : 0 ≤ x := mul_nonneg hmR.le ht.1
  have hx₁ : x ≤ (m : ℝ) := by
    simpa [x] using mul_le_mul_of_nonneg_left ht.2 hmR.le
  have hz₀ : 0 ≤ z := by
    have hz₀' : -(1 : ℝ) < (z : ℝ) := by
      have h := sub_half_lt_round x
      change x - 1 / 2 < (z : ℝ) at h
      linarith
    have : -(1 : ℤ) < z := by exact_mod_cast hz₀'
    omega
  have hz₁ : z ≤ m := by
    have hz₁' : (z : ℝ) < (m : ℝ) + 1 := by
      have h := round_le_add_half x
      change (z : ℝ) ≤ x + 1 / 2 at h
      linarith
    have : z < (m : ℤ) + 1 := by exact_mod_cast hz₁'
    omega
  let b := z.toNat
  have hbZ : (b : ℤ) = z := Int.toNat_of_nonneg hz₀
  have hbR : (b : ℝ) = (z : ℝ) := by exact_mod_cast hbZ
  have hbm : b ≤ m := by omega
  let d := b.gcd m
  let a := b / d
  let q := m / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_right b hm
  have hda : d ∣ b := Nat.gcd_dvd_left b m
  have hdq : d ∣ m := Nat.gcd_dvd_right b m
  have hq₀ : 0 < q := Nat.div_pos (Nat.le_of_dvd hm hdq) hd
  have hqm : q ≤ m := Nat.div_le_self m d
  have haq : a ≤ q := Nat.div_le_div_right hbm
  have hcoprime : Nat.Coprime a q := Nat.coprime_div_gcd_div_gcd hd
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq₀
  have hr : (a : ℝ) / (q : ℝ) = (b : ℝ) / (m : ℝ) := by
    exact Nat.cast_div_div_div_cancel_right hdq hda
  have hout : (H : ℝ) / ((q : ℝ) * n) < |t - (a : ℝ) / q| :=
    lt_of_not_ge (fun h => hdeep ⟨q, a, hq₀, hqm.trans hlimit, haq, hcoprime, h⟩)
  have hdist : (m : ℝ) * |t - (a : ℝ) / q| = |x - (z : ℝ)| := by
    rw [hr, ← hbR]
    calc
      (m : ℝ) * |t - (b : ℝ) / m| = |(m : ℝ) * (t - (b : ℝ) / m)| := by
        rw [abs_mul, abs_of_pos hmR]
      _ = |x - (b : ℝ)| := by
        congr 1
        dsimp [x]
        field_simp

  have hbase : (H : ℝ) / n ≤ (m : ℝ) * ((H : ℝ) / ((q : ℝ) * n)) := by
    have hqmR : (q : ℝ) ≤ (m : ℝ) := by exact_mod_cast hqm
    rw [div_mul_eq_div_div, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hnR.le
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hqR).2
    nlinarith [mul_le_mul_of_nonneg_right hqmR (Nat.cast_nonneg H : 0 ≤ (H : ℝ))]
  change (H : ℝ) / n < |x - (z : ℝ)|
  rw [← hdist]
  exact hbase.trans_lt (mul_lt_mul_of_pos_left hout hmR)

end GoldbachVaughan


open Filter

namespace GoldbachVaughan

set_option maxHeartbeats 2500000 in
theorem type1_cut_parameters (n : ℕ) (hn : 1 ≤ n) :
    let x := (n : ℝ)
    let U := ⌊x ^ (1/16 : ℝ)⌋₊
    let Q₁ := ⌊x ^ (1/3 : ℝ)⌋₊
    let H : ℕ := 256 * Q₁ * (Nat.log 2 (n+2))^2
    let δ := 1 / (2*x ^ (2/3 : ℝ))
    U^2 ≤ Q₁ ∧ (U : ℝ)^2 ≤ x ^ (1/8 : ℝ) ∧
      0 < δ ∧ δ ≤ 1/2 ∧ δ ≤ (H : ℝ) / x ∧ 1 / (2*δ) = x ^ (2/3 : ℝ) := by
  intro x U Q₁ H δ
  have hx₁ : 1 ≤ x := by
    change (1 : ℝ) ≤ (n : ℝ)
    exact_mod_cast hn
  have hx : 0 < x := zero_lt_one.trans_le hx₁
  have hp : 0 < x ^ (2/3 : ℝ) := Real.rpow_pos_of_pos hx _
  have hu : (U : ℝ) ≤ x ^ (1/16 : ℝ) := Nat.floor_le (by positivity)
  have husq : (U : ℝ)^2 ≤ x ^ (1/8 : ℝ) := calc
    _ ≤ (x ^ (1/16 : ℝ))^2 := by gcongr
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
      norm_num
  have hUQ : U^2 ≤ Q₁ := Nat.le_floor (by
    push_cast
    exact husq.trans (Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num)))
  have hq₁ : 1 ≤ Q₁ := Nat.le_floor (by
    push_cast
    exact Real.one_le_rpow hx₁ (by norm_num))
  have hq₁R : 1 ≤ (Q₁ : ℝ) := by exact_mod_cast hq₁
  have hq : x ^ (1/3 : ℝ) ≤ 2 * (Q₁ : ℝ) := by
    have hf : x ^ (1/3 : ℝ) < (Q₁ : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hlog : 1 ≤ Nat.log 2 (n+2) := Nat.log_pos (by decide) (by omega)
  have hlogH : Q₁ ≤ H := by
    dsimp [H]
    calc
      Q₁ = 1 * Q₁ * 1 := by simp
      _ ≤ 256 * Q₁ * (Nat.log 2 (n+2))^2 := by
        exact mul_le_mul' (mul_le_mul' (by decide : (1 : ℕ) ≤ 256) le_rfl)
          (by simpa using pow_le_pow_left' hlog 2)
  have hlogHR : (Q₁ : ℝ) ≤ (H : ℝ) := by exact_mod_cast hlogH
  have hδn : δ * x = x ^ (1/3 : ℝ) / 2 := by
    dsimp [δ]
    rw [div_mul_eq_mul_div, one_mul]
    apply (div_eq_div_iff (show 2*x ^ (2/3 : ℝ) ≠ 0 by positivity) (by norm_num)).2
    rw [show x ^ (1/3 : ℝ) * (2 * x ^ (2/3 : ℝ)) =
      2 * (x ^ (2/3 : ℝ) * x ^ (1/3 : ℝ)) by ring,
      ← Real.rpow_add hx]
    norm_num [mul_comm]
  refine ⟨hUQ, husq, by dsimp [δ]; positivity, ?_, ?_, ?_⟩
  · dsimp [δ]
    have hxp : 1 ≤ x ^ (2/3 : ℝ) := Real.one_le_rpow hx₁ (by norm_num)
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  · apply (le_div_iff₀ hx).2
    rw [hδn]
    linarith
  · dsimp [δ]
    field_simp

set_option maxHeartbeats 2500000 in
theorem eventually_type1_power_budget (C e : ℝ) (hC : 0 < C) (he : 0 < e) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      C * (n : ℝ)^ (23/24 : ℝ) * Real.log (n : ℝ)^2 ≤ e * (n : ℝ) := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop (s := 1/24) 2 (by norm_num)).bound
    (div_pos he hC)
  have hbound : ∀ᶠ x : ℝ in atTop, C*x^(23/24 : ℝ) * Real.log x^2 ≤ e*x := by
    filter_upwards [hsmall, eventually_ge_atTop (1 : ℝ)] with x hl hx₁
    have hx : 0 < x := zero_lt_one.trans_le hx₁
    have hpow : 0 ≤ x^(1/24 : ℝ) := by positivity
    have hlog : Real.log x^2 ≤ (e/C)*x^(1/24 : ℝ) := by
      have hrealPow : Real.log x ^ (2 : ℝ) = Real.log x ^ (2 : ℕ) := by
        simpa only [Nat.cast_ofNat] using Real.rpow_natCast (Real.log x) 2
      apply (le_abs_self _).trans
      simpa only [hrealPow, Real.norm_eq_abs,
        abs_of_nonneg hpow] using hl
    calc
      _ ≤ C*x^(23/24 : ℝ) * ((e/C)*x^(1/24 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = e * (x^(23/24 : ℝ) * x^(1/24 : ℝ)) := by field_simp
      _ = _ := by rw [← Real.rpow_add hx]; norm_num
  obtain ⟨X, hX⟩ := eventually_atTop.mp hbound
  refine ⟨⌈X⌉₊, fun n hn => hX _ ((Nat.le_ceil X).trans ?_)⟩
  exact_mod_cast hn

end GoldbachVaughan


open Filter
open scoped Topology

set_option maxHeartbeats 2500000 in
private theorem frontierTypeIPowerScalars (x L : ℝ) (hx : 1 ≤ x) :
    0 ≤ x ^ (11 / 12 : ℝ) * L ^ 2 ∧
    x ^ (11 / 12 : ℝ) * L ^ 2 ≤ x * L ^ 2 ∧
    0 ≤ x ^ (23 / 24 : ℝ) * L ^ 2 ∧
    (x ^ (23 / 24 : ℝ) * L ^ 2) ^ 2 = (x * L ^ 2) * (x ^ (11 / 12 : ℝ) * L ^ 2) := by
  have hxp : 0 < x := zero_lt_one.trans_le hx
  have hle : x ^ (11 / 12 : ℝ) ≤ x := by
    simpa using Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (11 / 12 : ℝ) ≤ 1)
  have hmul : (x ^ (23 / 24 : ℝ)) ^ 2 = x ^ (11 / 12 : ℝ) * x := by
    calc
      _ = (x ^ (23 / 24 : ℝ)) ^ ((2 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ = x ^ ((23 / 24 : ℝ) * ((2 : ℕ) : ℝ)) := (Real.rpow_mul hxp.le _ _).symm
      _ = x ^ ((11 / 12 : ℝ) + 1) := by congr 1; norm_num
      _ = _ := by rw [Real.rpow_add hxp, Real.rpow_one]
  refine ⟨by positivity, mul_le_mul_of_nonneg_right hle (sq_nonneg _), by positivity, ?_⟩
  rw [mul_pow, hmul]
  ring

set_option maxHeartbeats 2500000 in
private theorem frontierTypeIAsymptotic (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      60 * (n : ℝ) ^ (23 / 24 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ ε * (n : ℝ) := by
  have hlim : Tendsto (fun n : ℕ => Real.log (n : ℝ) ^ 2 / (n : ℝ) ^ (1 / 24 : ℝ))
      atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop ((2 : ℕ) : ℝ)
      (by norm_num : (0 : ℝ) < 1 / 24)).tendsto_div_nhds_zero
    simpa only [Function.comp_def, Real.rpow_natCast] using
      h.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have he := hlim.eventually_lt_const (by positivity : 0 < ε / 60)
  apply eventually_atTop.1
  filter_upwards [he, eventually_ge_atTop 1] with n hsmall hn
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog : Real.log (n : ℝ) ^ 2 ≤ (ε / 60) * (n : ℝ) ^ (1 / 24 : ℝ) :=
    (div_le_iff₀ (Real.rpow_pos_of_pos hn' _)).mp hsmall.le
  have hpow : (n : ℝ) ^ (23 / 24 : ℝ) * (n : ℝ) ^ (1 / 24 : ℝ) = (n : ℝ) := by
    rw [← Real.rpow_add hn']
    norm_num
  calc
    _ ≤ 60 * (n : ℝ) ^ (23 / 24 : ℝ) * ((ε / 60) * (n : ℝ) ^ (1 / 24 : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = ε * ((n : ℝ) ^ (23 / 24 : ℝ) * (n : ℝ) ^ (1 / 24 : ℝ)) := by ring
    _ = _ := by rw [hpow]



open MeasureTheory

set_option maxHeartbeats 2500000 in
private theorem frontierRestrictedProductHolder (s : Set ℝ) (hs : MeasurableSet s)
    (a b p : ℝ → ℂ) (ha : Continuous a) (hb : Continuous b)
    (hpNorm : ∀ t, ‖p t‖ = 1) :
    ‖∫ t in (0 : ℝ)..1, s.indicator (fun x => a x * b x * p x) t‖ ≤
      Real.sqrt (∫ t in s ∩ Set.Ioc (0 : ℝ) 1, ‖a t‖ ^ 2) *
      Real.sqrt (∫ t in s ∩ Set.Ioc (0 : ℝ) 1, ‖b t‖ ^ 2) := by
  let ν := volume.restrict (s ∩ Set.Ioc (0 : ℝ) 1)
  let A := fun x => a x * b x * p x
  let u := fun t => ‖a t‖
  let v := fun t => ‖b t‖
  have hu : Continuous u := ha.norm
  have hv : Continuous v := hb.norm
  have huLp : MemLp u (ENNReal.ofReal (2 : ℝ)) ν := by
    simpa using (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mpr
      (((hu.pow 2).intervalIntegrable (0 : ℝ) 1).1.mono_set Set.inter_subset_right)
  have hvLp : MemLp v (ENNReal.ofReal (2 : ℝ)) ν := by
    simpa using (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).mpr
      (((hv.pow 2).intervalIntegrable (0 : ℝ) 1).1.mono_set Set.inter_subset_right)
  have hHolder := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun t => norm_nonneg (a t))
    (Filter.Eventually.of_forall fun t => norm_nonneg (b t)) huLp hvLp
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_indicator hs, Measure.restrict_restrict hs]
  change ‖∫ t, A t ∂ν‖ ≤
    Real.sqrt (∫ t, u t ^ 2 ∂ν) * Real.sqrt (∫ t, v t ^ 2 ∂ν)
  calc
    _ ≤ ∫ t, ‖A t‖ ∂ν := norm_integral_le_integral_norm _
    _ = ∫ t, u t * v t ∂ν := by
      apply integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      simp [A, u, v, hpNorm]
    _ ≤ _ := by simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using hHolder


set_option maxHeartbeats 2500000 in
private theorem frontierMaskedSquareBudget (s : Set ℝ) (hs : MeasurableSet s)
    (a b p : ℝ → ℂ) (ha : Continuous a) (hb : Continuous b) (hp : Continuous p)
    (hpNorm : ∀ t, ‖p t‖ = 1) (X Y Z : ℝ)
    (hY : 0 ≤ Y) (hYX : Y ≤ X) (hZ : 0 ≤ Z) (hZsq : Z ^ 2 = X * Y)
    (hErr : (∫ t in s ∩ Set.Ioc (0 : ℝ) 1, ‖a t - b t‖ ^ 2) ≤ 21 * Y)
    (hFull : (∫ t in (0 : ℝ)..1, ‖a t‖ ^ 2) ≤ 2 * X) :
    ‖(∫ t in (0 : ℝ)..1, s.indicator (fun u => a u ^ 2 * p u) t) -
      (∫ t in (0 : ℝ)..1, s.indicator (fun u => b u ^ 2 * p u) t)‖ ≤ 60 * Z := by
  let ν := volume.restrict (s ∩ Set.Ioc (0 : ℝ) 1)
  let u := fun t => ‖a t‖ ^ 2
  let v := fun t => ‖a t - b t‖ ^ 2
  let w := fun t => ‖a t + b t‖ ^ 2
  let A := ∫ t, v t ∂ν
  let B := ∫ t, w t ∂ν
  let U := ∫ t, u t ∂ν
  have hu : Continuous u := ha.norm.pow 2
  have hv : Continuous v := (ha.sub hb).norm.pow 2
  have hw : Continuous w := (ha.add hb).norm.pow 2
  have hUi : Integrable u ν := (hu.intervalIntegrable (0 : ℝ) 1).1.mono_set Set.inter_subset_right
  have hAi : Integrable v ν := (hv.intervalIntegrable (0 : ℝ) 1).1.mono_set Set.inter_subset_right
  have hBi : Integrable w ν := (hw.intervalIntegrable (0 : ℝ) 1).1.mono_set Set.inter_subset_right
  have hUm : U ≤ 2 * X := by
    refine le_trans ?_ hFull
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact setIntegral_mono_set (hu.intervalIntegrable (0 : ℝ) 1).1
      (Filter.Eventually.of_forall (fun t => sq_nonneg ‖a t‖))
      (Filter.Eventually.of_forall fun t ht => ht.2)
  have hB : B ≤ 58 * X := by
    have hPt (t : ℝ) : w t ≤ 8 * u t + 2 * v t := by
      have ht : ‖a t + b t‖ ≤ 2 * ‖a t‖ + ‖a t - b t‖ := by
        calc
          _ = ‖(2 : ℂ) * a t - (a t - b t)‖ := congrArg norm (by ring)
          _ ≤ ‖(2 : ℂ) * a t‖ + ‖a t - b t‖ := norm_sub_le _ _
          _ = _ := by norm_num [norm_mul]
      change ‖a t + b t‖ ^ 2 ≤ 8 * ‖a t‖ ^ 2 + 2 * ‖a t - b t‖ ^ 2
      calc
        _ ≤ (2 * ‖a t‖ + ‖a t - b t‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ht 2
        _ ≤ _ := by nlinarith only [sq_nonneg (2 * ‖a t‖ - ‖a t - b t‖)]
    have hInt : B ≤ 8 * U + 2 * A := by
      have hm := integral_mono hBi ((hUi.const_mul 8).add (hAi.const_mul 2)) hPt
      change B ≤ (∫ t, 8 * u t + 2 * v t ∂ν) at hm
      rw [integral_add (hUi.const_mul 8) (hAi.const_mul 2), integral_const_mul,
        integral_const_mul] at hm
      exact hm
    have hAm : A ≤ 21 * Y := hErr
    linarith only [hInt, hUm, hAm, hYX]
  have hA₀ : 0 ≤ A := integral_nonneg (fun t => sq_nonneg ‖a t - b t‖)
  have hB₀ : 0 ≤ B := integral_nonneg (fun t => sq_nonneg ‖a t + b t‖)
  have hP : A * B ≤ (60 * Z) ^ 2 := by
    calc
      _ ≤ (21 * Y) * (58 * X) := mul_le_mul hErr hB hB₀ (by positivity)
      _ = 1218 * Z ^ 2 := by rw [hZsq]; ring
      _ ≤ _ := by nlinarith only [sq_nonneg Z]
  have factor :
      (∫ t in (0 : ℝ)..1, s.indicator (fun x => a x ^ 2 * p x) t) -
        (∫ t in (0 : ℝ)..1, s.indicator (fun x => b x ^ 2 * p x) t) =
        ∫ t in (0 : ℝ)..1, s.indicator (fun x => (a x - b x) * (a x + b x) * p x) t := by
    have hIA : IntervalIntegrable (fun t => a t ^ 2 * p t) volume (0 : ℝ) 1 :=
      ((ha.pow 2).mul hp).intervalIntegrable (0 : ℝ) 1
    have hIB : IntervalIntegrable (fun t => b t ^ 2 * p t) volume (0 : ℝ) 1 :=
      ((hb.pow 2).mul hp).intervalIntegrable (0 : ℝ) 1
    have hIA' : IntervalIntegrable (s.indicator (fun x => a x ^ 2 * p x)) volume (0 : ℝ) 1 :=
      ⟨hIA.1.indicator hs, hIA.2.indicator hs⟩
    have hIB' : IntervalIntegrable (s.indicator (fun x => b x ^ 2 * p x)) volume (0 : ℝ) 1 :=
      ⟨hIB.1.indicator hs, hIB.2.indicator hs⟩
    rw [← intervalIntegral.integral_sub hIA' hIB']
    apply intervalIntegral.integral_congr
    intro t ht
    by_cases hts : t ∈ s
    · simp only [Set.indicator_of_mem hts]
      ring
    · simp only [Set.indicator_of_notMem hts, sub_zero]
  rw [factor]
  calc
    _ ≤ Real.sqrt A * Real.sqrt B :=
      frontierRestrictedProductHolder s hs (fun t => a t - b t) (fun t => a t + b t) p
        (ha.sub hb) (ha.add hb) hpNorm
    _ = Real.sqrt (A * B) := (Real.sqrt_mul hA₀ B).symm
    _ ≤ Real.sqrt ((60 * Z) ^ 2) := Real.sqrt_le_sqrt hP
    _ = _ := Real.sqrt_sq (by positivity)


set_option maxHeartbeats 2500000 in
private noncomputable def frontierTypeIExpSum (n : ℕ) (w : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), (w k : ℂ) * packetApproxParsevalPhase ((k : ℝ) * t)

set_option maxHeartbeats 2500000 in
private noncomputable def frontierTypeIShortMangoldt (U k : ℕ) : ℝ :=
  if k ≤ U then ArithmeticFunction.vonMangoldt k else 0

set_option maxHeartbeats 2500000 in
private theorem frontierTypeIMangoldtSqLe {n k : ℕ} (hk : k ≤ n) :
    (ArithmeticFunction.vonMangoldt k) ^ 2 ≤ Real.log (n : ℝ) ^ 2 := by
  have hlog : Real.log (k : ℝ) ≤ Real.log (n : ℝ) := by
    by_cases hk0 : k = 0
    · simpa [hk0] using Real.log_natCast_nonneg n
    · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hk0) (by exact_mod_cast hk)
  exact pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg
    (ArithmeticFunction.vonMangoldt_le_log.trans hlog) _

set_option maxHeartbeats 2500000 in
private theorem frontierTypeIMangoldtEnergy (n : ℕ) (hn : 1 ≤ n) :
    (∫ t in (0 : ℝ)..1, ‖frontierTypeIExpSum n ArithmeticFunction.vonMangoldt t‖ ^ 2) ≤
      2 * (n : ℝ) * Real.log (n : ℝ) ^ 2 := by
  calc
    _ = ∑ k ∈ Finset.range (n + 1), ArithmeticFunction.vonMangoldt k ^ 2 :=
      frontierDeepParseval n ArithmeticFunction.vonMangoldt
    _ ≤ ∑ _k ∈ Finset.range (n + 1), Real.log (n : ℝ) ^ 2 :=
      Finset.sum_le_sum fun k hk =>
        frontierTypeIMangoldtSqLe (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    _ = ((n : ℝ) + 1) * Real.log (n : ℝ) ^ 2 := by simp
    _ ≤ _ := by
      have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact mul_le_mul_of_nonneg_right (by linarith only [hnR]) (sq_nonneg _)

set_option maxHeartbeats 2500000 in
private theorem frontierTypeIMaskedEnergyLe (s : Set ℝ) (hs : MeasurableSet s)
    (n : ℕ) (w : ℕ → ℝ) :
    (∫ t in (0 : ℝ)..1, s.indicator (fun x => ‖frontierTypeIExpSum n w x‖ ^ 2) t) ≤
      ∫ t in (0 : ℝ)..1, ‖frontierTypeIExpSum n w t‖ ^ 2 := by
  let f : ℝ → ℝ := fun t => ‖frontierTypeIExpSum n w t‖ ^ 2
  have hf : Continuous f := by
    dsimp only [f, frontierTypeIExpSum, packetApproxParsevalPhase]
    fun_prop
  have hi : Integrable f (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    (hf.intervalIntegrable (0 : ℝ) 1).1
  simp only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  change (∫ t, s.indicator f t ∂volume.restrict (Set.Ioc (0 : ℝ) 1)) ≤
    ∫ t, f t ∂volume.restrict (Set.Ioc (0 : ℝ) 1)
  refine integral_mono (hi.indicator hs) hi fun t => ?_
  by_cases ht : t ∈ s
  · rw [Set.indicator_of_mem ht]
  · rw [Set.indicator_of_notMem ht]
    exact sq_nonneg _

set_option maxHeartbeats 2500000 in
private theorem frontierTypeIMaskedTruncatedBound (s : Set ℝ) (hs : MeasurableSet s)
    (n U : ℕ) :
    (∫ t in (0 : ℝ)..1,
      s.indicator (fun x => ‖frontierTypeIExpSum n (frontierTypeIShortMangoldt U) x‖ ^ 2) t) ≤
      ((U : ℝ) + 1) * Real.log (n : ℝ) ^ 2 := by
  let T := (Finset.range (n + 1)).filter (· ≤ U)
  have hT : T ⊆ Finset.range (U + 1) := by
    intro k hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2)
  have hsum :
      (∑ k ∈ Finset.range (n + 1), frontierTypeIShortMangoldt U k ^ 2) =
        ∑ k ∈ T, ArithmeticFunction.vonMangoldt k ^ 2 := by
    dsimp only [T]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k ≤ U <;> simp [frontierTypeIShortMangoldt, hk]
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, ‖frontierTypeIExpSum n (frontierTypeIShortMangoldt U) t‖ ^ 2 :=
      frontierTypeIMaskedEnergyLe s hs n (frontierTypeIShortMangoldt U)
    _ = ∑ k ∈ Finset.range (n + 1), frontierTypeIShortMangoldt U k ^ 2 :=
      frontierDeepParseval n (frontierTypeIShortMangoldt U)
    _ = ∑ k ∈ T, ArithmeticFunction.vonMangoldt k ^ 2 := hsum
    _ ≤ ∑ _k ∈ T, Real.log (n : ℝ) ^ 2 :=
      Finset.sum_le_sum fun k hk =>
        frontierTypeIMangoldtSqLe (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hk).1))
    _ ≤ ∑ _k ∈ Finset.range (U + 1), Real.log (n : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ => sq_nonneg _)
    _ = _ := by simp

set_option maxHeartbeats 2500000 in
private theorem frontierTypeIMaskedShortEnergy (s : Set ℝ) (hs : MeasurableSet s)
    (n : ℕ) (hn : 1 ≤ n) :
    let U := ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
    (∫ t in (0 : ℝ)..1,
      s.indicator (fun x => ‖frontierTypeIExpSum n (frontierTypeIShortMangoldt U) x‖ ^ 2) t) ≤
      2 * (n : ℝ) ^ (11 / 12 : ℝ) * Real.log (n : ℝ) ^ 2 := by
  intro U
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hU : (U : ℝ) ≤ (n : ℝ) ^ (1 / 16 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg (by positivity) _)
  have hOne : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 16 : ℝ) :=
    Real.one_le_rpow hnR (by norm_num)
  have hPow : (n : ℝ) ^ (1 / 16 : ℝ) ≤ (n : ℝ) ^ (11 / 12 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
  exact (frontierTypeIMaskedTruncatedBound s hs n U).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hU, hOne, hPow]) (sq_nonneg _))


set_option maxHeartbeats 2500000 in
theorem Conjectures.Goldbach.FrontierVaughanType1Elimination :
    let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let Λ := ArithmeticFunction.vonMangoldt; let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ); let U := fun n : ℕ => ⌊(n:ℝ)^(1/16:ℝ)⌋₊; let typeII := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => U n < a ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a); let Jdeep := fun (n : ℕ) (u v : ℕ → ℝ) => intervalIntegral (fun t => (wideArcs n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n:ℝ)*x)) t) (0:ℝ) 1 MeasureTheory.volume; ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ‖Jdeep n Λ Λ - Jdeep n (typeII n) (typeII n)‖ ≤ e * (n : ℝ) := by
  intro E S Q Q₁ H wideArcs Λ μ U typeII Jdeep e he
  obtain ⟨N, hN⟩ := GoldbachVaughan.eventually_type1_power_budget 60 e (by norm_num) he
  refine ⟨max N 1, ?_⟩
  intro n hn
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hn0 : 0 < n := hn1
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  let s := (wideArcs n)ᶜ
  have hs : MeasurableSet s := (frontierArc_measurable n (Q₁ n) (H n)).compl
  let δ : ℝ := 1 / (2 * (n : ℝ)^(2/3 : ℝ))
  obtain ⟨hUQ, hUsq, hδ, hδhalf, hδle, hδInv⟩ := GoldbachVaughan.type1_cut_parameters n hn1
  have hUn : (U n)^2 ≤ n := by
    have hp : ((U n : ℝ)^2) ≤ (n : ℝ) :=
      hUsq.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hnR (by norm_num : (1/8:ℝ) ≤ 1))
    exact_mod_cast hp
  have hcut (d : ℕ) (hd : d ∈ Finset.Icc 1 ((U n)^2))
      (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (hts : t ∈ s) :
      δ ≤ |(d:ℝ)*t - (round ((d:ℝ)*t) : ℝ)| := by
    have hd₀ := (Finset.mem_Icc.mp hd).1
    have hdQ := (Finset.mem_Icc.mp hd).2.trans hUQ
    exact hδle.trans (GoldbachVaughan.deep_arc_nearest_integer_distance
      n (H n) (Q₁ n) d t hn0 hd₀ hdQ ht hts).le
  have hscl := GoldbachVaughan.type1_cutoff_energy_scale (U := U n)
    (zero_lt_one.trans_le hnR) hUsq
  obtain ⟨hM, hZ⟩ := GoldbachVaughan.type1_convolution_energies n (U n) hn1 hUn
    s hs δ hδ hδhalf hcut hδInv hscl
  let a₀ := GoldbachVaughan.exponentialSum n (GoldbachVaughan.low (U n) ArithmeticFunction.vonMangoldt)
  let b₀ := GoldbachVaughan.exponentialSum n (fun k => (GoldbachVaughan.low (U n)
    ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) * ArithmeticFunction.log) k)
  let c₀ := GoldbachVaughan.exponentialSum n (fun k => (GoldbachVaughan.low (U n)
    ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) *
    GoldbachVaughan.low (U n) ArithmeticFunction.vonMangoldt *
    ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℝ)) k)
  have hshort := frontierTypeIMaskedShortEnergy s hs n hn1
  dsimp only at hshort
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator hs, Set.inter_comm] at hshort
  change (∫ t in s ∩ Set.Ioc (0:ℝ) 1, ‖a₀ t‖^2) ≤
    2 * (n : ℝ)^(11/12 : ℝ) * (Real.log (n : ℝ))^2 at hshort
  have hshort' : (∫ t in s ∩ Set.Ioc (0:ℝ) 1, ‖a₀ t‖^2) ≤
      2 * (n : ℝ)^(11/12 : ℝ)*(Real.log (n : ℝ))^2 := by
    simpa only [mul_assoc] using hshort
  have hFull := frontierTypeIMangoldtEnergy n hn1
  change (∫ t in (0 : ℝ)..1, ‖S n Λ t‖^2) ≤
    2 * (n : ℝ) * (Real.log (n : ℝ))^2 at hFull
  let X := (n : ℝ) * (Real.log (n : ℝ))^2
  let Y := (n : ℝ)^(11/12 : ℝ) * (Real.log (n : ℝ))^2
  let Z := (n : ℝ)^(23/24 : ℝ) * (Real.log (n : ℝ))^2
  have hErr : (∫ t in s ∩ Set.Ioc (0:ℝ) 1,
      ‖S n Λ t - S n (typeII n) t‖^2) ≤ 21*Y := by
    simp_rw [show ∀ t, S n Λ t - S n (typeII n) t = a₀ t + b₀ t - c₀ t from
      fun t => GoldbachVaughan.exponential_vaughan_difference n (U n) t]
    refine (GoldbachVaughan.restricted_energy_sub_three s a₀ b₀ c₀
      (GoldbachVaughan.exponentialSum_continuous ..)
      (GoldbachVaughan.exponentialSum_continuous ..)
      (GoldbachVaughan.exponentialSum_continuous ..)).trans ?_
    change (∫ t in s ∩ Set.Ioc (0:ℝ) 1, ‖b₀ t‖^2) ≤ 4*Y at hM
    change (∫ t in s ∩ Set.Ioc (0:ℝ) 1, ‖c₀ t‖^2) ≤ Y at hZ
    have hs' : (∫ t in s ∩ Set.Ioc (0:ℝ) 1, ‖a₀ t‖^2) ≤ 2*Y := by
      simpa only [Y, mul_assoc] using hshort'
    linarith only [hs', hM, hZ]
  obtain ⟨hY, hYX, hZnonneg, hZsq⟩ := frontierTypeIPowerScalars (n : ℝ) (Real.log (n : ℝ)) hnR
  let p := fun t : ℝ => E (-(n:ℝ)*t)
  have hp : Continuous p := by dsimp [p, E]; fun_prop
  have hpnorm (t : ℝ) : ‖p t‖ = 1 := by
    dsimp [p, E]
    simp [Complex.norm_exp, Complex.mul_re]
  have henergyFull : (∫ t in (0 : ℝ)..1, ‖S n Λ t‖^2) ≤ 2*X := by
    dsimp [X]
    simpa only [mul_assoc] using hFull
  have hfinal := frontierMaskedSquareBudget s hs (S n Λ) (S n (typeII n)) p
    (GoldbachVaughan.exponentialSum_continuous ..)
    (GoldbachVaughan.exponentialSum_continuous ..) hp hpnorm
    X Y Z hY hYX hZnonneg hZsq hErr henergyFull
  apply (show ‖Jdeep n Λ Λ - Jdeep n (typeII n) (typeII n)‖ ≤ 60*Z from by
    simpa only [Jdeep, s, p, pow_two] using hfinal).trans
  simpa only [Z, mul_assoc] using hN n ((le_max_left _ _).trans hn)

end

section

namespace PacketExteriorCongruence

/- Count signed nonzero right-hand sides and bounded arguments in a linear congruence.
For every right-hand side, the arguments lie in one class modulo `d / gcd a d`.
The bound also applies to `a = 0`. -/
set_option maxHeartbeats 2500000 in
theorem card_congruence_pairs_le (a d M K : ℕ) (hd : 0 < d) (s : Finset (ℕ × ℤ))
    (hs : ∀ p ∈ s, 1 ≤ p.1 ∧ p.1 ≤ M ∧ p.2 ≠ 0 ∧ p.2.natAbs ≤ K ∧
      ((a : ℤ) * (p.1 : ℤ) ≡ p.2 [ZMOD (d : ℤ)])) :
    s.card ≤ 2 * (K / Nat.gcd a d) * (M / (d / Nat.gcd a d) + 1) := by
  classical
  let h := Nat.gcd a d
  let q := d / h
  have hh : 0 < h := Nat.gcd_pos_of_pos_right a hd
  have ha : (h : ℤ) ∣ (a : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left a d)
  have hdvd : (h : ℤ) ∣ (d : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right a d)
  have hk_dvd (p : ℕ × ℤ) (hp : p ∈ s) : h ∣ p.2.natAbs := by
    have hmod := (hs p hp).2.2.2.2.of_dvd hdvd
    exact Int.natCast_dvd.mp (hmod.dvd_iff.mp (dvd_mul_of_dvd_left ha (p.1 : ℤ)))
  let f (p : ℕ × ℤ) : (ℕ × Bool) × ℕ :=
    ((p.2.natAbs / h, decide (0 ≤ p.2)), p.1 / q)
  let t : Finset ((ℕ × Bool) × ℕ) :=
    (Finset.Icc 1 (K / h) ×ˢ (Finset.univ : Finset Bool)) ×ˢ
      Finset.range (M / q + 1)
  have hmaps : Set.MapsTo f (s : Set (ℕ × ℤ)) (t : Set ((ℕ × Bool) × ℕ)) := by
    intro p hp
    rcases hs p hp with ⟨_, hM, hne, hK, _⟩
    have hle : h ≤ p.2.natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (hk_dvd p hp)
    have hfpos : 0 < p.2.natAbs / h := Nat.div_pos hle hh
    have hfbound : p.2.natAbs / h ≤ K / h := Nat.div_le_div_right hK
    exact Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hfpos, hfbound⟩, Finset.mem_univ _⟩,
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hM))⟩
  have hinj : (s : Set (ℕ × ℤ)).InjOn f := by
    intro p hp r hr hpr
    have hquotK : p.2.natAbs / h = r.2.natAbs / h :=
      congrArg (fun z : (ℕ × Bool) × ℕ => z.1.1) hpr
    have hmag : p.2.natAbs = r.2.natAbs := by
      calc
        p.2.natAbs = p.2.natAbs / h * h := (Nat.div_mul_cancel (hk_dvd p hp)).symm
        _ = r.2.natAbs / h * h := congrArg (fun z : ℕ => z * h) hquotK
        _ = r.2.natAbs := Nat.div_mul_cancel (hk_dvd r hr)
    have hsign : decide (0 ≤ p.2) = decide (0 ≤ r.2) :=
      congrArg (fun z : (ℕ × Bool) × ℕ => z.1.2) hpr
    have hk : p.2 = r.2 := by
      by_cases hp0 : 0 ≤ p.2
      · have hr0 : 0 ≤ r.2 := by simpa [hp0] using hsign.symm
        simpa only [Int.natAbs_of_nonneg hp0, Int.natAbs_of_nonneg hr0]
          using congrArg (fun z : ℕ => (z : ℤ)) hmag
      · have hr0 : ¬ 0 ≤ r.2 := by simpa [hp0] using hsign.symm
        have hpneg : p.2 ≤ 0 := (lt_of_not_ge hp0).le
        have hrneg : r.2 ≤ 0 := (lt_of_not_ge hr0).le
        have hneg : -p.2 = -r.2 := by
          simpa only [Int.ofNat_natAbs_of_nonpos hpneg, Int.ofNat_natAbs_of_nonpos hrneg]
            using congrArg (fun z : ℕ => (z : ℤ)) hmag
        exact neg_injective hneg
    have hpmod := (hs p hp).2.2.2.2
    have hrmod := (hs r hr).2.2.2.2
    rw [← hk] at hrmod
    have hmul : a * p.1 ≡ a * r.1 [MOD d] := by
      apply Int.natCast_modEq_iff.mp
      simpa only [Nat.cast_mul] using hpmod.trans hrmod.symm
    have hrem : p.1 % q = r.1 % q := by
      have hmod := hmul.cancel_left_div_gcd hd
      simpa only [q, h, Nat.gcd_comm d a] using
        (show p.1 % (d / Nat.gcd d a) = r.1 % (d / Nat.gcd d a) from hmod)
    have hquotE : p.1 / q = r.1 / q :=
      congrArg (fun z : (ℕ × Bool) × ℕ => z.2) hpr
    have he : p.1 = r.1 := by
      calc
        p.1 = q * (p.1 / q) + p.1 % q := (Nat.div_add_mod p.1 q).symm
        _ = q * (r.1 / q) + r.1 % q := by rw [hquotE, hrem]
        _ = r.1 := Nat.div_add_mod r.1 q
    exact Prod.ext he hk
  calc
    s.card ≤ t.card := Finset.card_le_card_of_injOn f hmaps hinj
    _ = 2 * (K / h) * (M / q + 1) := by
      simp only [t, Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel,
        Finset.card_univ, Fintype.card_bool, Finset.card_range]
      rw [Nat.mul_comm (K / h) 2]

end PacketExteriorCongruence


end

section

open Finset MeasureTheory
open scoped ENNReal

namespace PacketGridOverlap

set_option maxHeartbeats 2500000 in
noncomputable def gridInterval (d a : ℕ) (u : ℝ) : Set ℝ :=
  Set.Icc ((a : ℝ)/d - u/d) ((a : ℝ)/d + u/d)

set_option maxHeartbeats 2500000 in
noncomputable def intersection (d e : ℕ) (u v : ℝ) (R : Set ℝ) (p : ℕ × ℕ) : Set ℝ :=
  (R ∩ gridInterval d p.1 u) ∩ gridInterval e p.2 v

set_option maxHeartbeats 2500000 in
noncomputable def pairs (d e : ℕ) (u v : ℝ) (R : Set ℝ) : Finset (ℕ × ℕ) := by
  classical
  exact ((range (d+1)) ×ˢ (range (e+1))).filter fun p =>
    (intersection d e u v R p).Nonempty

set_option maxHeartbeats 2500000 in
private theorem grid_cover {d : ℕ} (hd : 0 < d) {t u : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hu : |(d : ℝ)*t - (round ((d : ℝ)*t) : ℝ)| ≤ u) :
    ∃ a ∈ range (d+1), t ∈ gridInterval d a u := by
  let z := round ((d : ℝ)*t)
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hzlo : (0:ℤ) ≤ z := by
    have h := sub_half_lt_round ((d : ℝ)*t)
    have h0 : 0 ≤ (d : ℝ)*t := mul_nonneg hd'.le ht.1
    have h' : (-1:ℝ) < z := by dsimp only [z]; linarith only [h,h0]
    have h'' : (-1:ℤ) < z := by exact_mod_cast h'
    omega
  have hzhi : z ≤ d := by
    have h := round_le_add_half ((d : ℝ)*t)
    have h0 : (d : ℝ)*t ≤ d := mul_le_of_le_one_right hd'.le ht.2
    have h' : (z:ℝ) < (d:ℝ)+1 := by dsimp only [z]; linarith only [h,h0]
    have h'' : z < (d:ℤ)+1 := by exact_mod_cast h'
    omega
  let a := z.toNat
  have haInt : (a:ℤ) = z := Int.toNat_of_nonneg hzlo
  have haR : (a:ℝ) = (z:ℝ) := by exact_mod_cast haInt
  have ha : a ∈ range (d+1) := mem_range.mpr (by omega)
  refine ⟨a,ha,?_⟩
  have habs : |t - (a:ℝ)/d| ≤ u/d := by
    apply (le_div_iff₀ hd').mpr
    calc
      _ = |(d : ℝ)*(t - (a : ℝ)/d)| := by rw [abs_mul,abs_of_pos hd',mul_comm]
      _ = |(d : ℝ)*t - (z:ℝ)| := by rw [haR]; congr 1; field_simp
      _ ≤ u := hu
  have h := abs_le.mp habs
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

/- Every pair retained by the actual masked intersection satisfies the
corresponding bound on the distance between its centers. -/
set_option maxHeartbeats 2500000 in
theorem center_distance {d e : ℕ} {u v : ℝ} {R : Set ℝ} {p : ℕ × ℕ}
    (hp : p ∈ pairs d e u v R) :
    |(p.1:ℝ)/d - (p.2:ℝ)/e| ≤ u/d + v/e := by
  classical
  unfold pairs at hp
  have hp' : (intersection d e u v R p).Nonempty := (mem_filter.mp hp).2
  obtain ⟨t,ht⟩ := hp'
  have h₁ : |t - (p.1:ℝ)/d| ≤ u/d := by
    have := ht.1.2
    change (p.1:ℝ)/d-u/d ≤ t ∧ t ≤ (p.1:ℝ)/d+u/d at this
    exact abs_le.mpr ⟨by linarith [this.1],by linarith [this.2]⟩
  have h₂ : |t - (p.2:ℝ)/e| ≤ v/e := by
    have := ht.2
    change (p.2:ℝ)/e-v/e ≤ t ∧ t ≤ (p.2:ℝ)/e+v/e at this
    exact abs_le.mpr ⟨by linarith [this.1],by linarith [this.2]⟩
  calc
    _ ≤ |(p.1:ℝ)/d - t| + |t - (p.2:ℝ)/e| := abs_sub_le _ _ _
    _ ≤ _ := add_le_add (by rwa [abs_sub_comm]) h₂

/- The signed numerator of the difference of two grid centers is bounded
by the sum of their scaled radii. The gcd can be supplied as any common divisor. -/
set_option maxHeartbeats 2500000 in
theorem cross_difference_le {d e g : ℕ} (hd : 0 < d) (he : 0 < e) (hg : 0 < g)
    (hgd : g ∣ d) (hge : g ∣ e) {u v : ℝ} {R : Set ℝ} {p : ℕ × ℕ}
    (hp : p ∈ pairs d e u v R) :
    |(p.1:ℝ) * ((e/g : ℕ):ℝ) - (p.2:ℝ) * ((d/g : ℕ):ℝ)|
      ≤ (u*(e:ℝ)+v*(d:ℝ))/(g:ℝ) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have he' : 0 < (e : ℝ) := by exact_mod_cast he
  have hg' : 0 < (g : ℝ) := by exact_mod_cast hg
  have hdq : ((d/g : ℕ):ℝ) = (d:ℝ)/(g:ℝ) :=
    (eq_div_iff hg'.ne').mpr (by exact_mod_cast Nat.div_mul_cancel hgd)
  have heq : ((e/g : ℕ):ℝ) = (e:ℝ)/(g:ℝ) :=
    (eq_div_iff hg'.ne').mpr (by exact_mod_cast Nat.div_mul_cancel hge)
  rw [hdq, heq]
  have hprod : 0 ≤ (d:ℝ)*(e:ℝ)/(g:ℝ) := by positivity
  calc
    _ = |((p.1:ℝ)/d - (p.2:ℝ)/e) * ((d:ℝ)*(e:ℝ)/(g:ℝ))| := by
      congr 1
      field_simp <;> ring
    _ = |(p.1:ℝ)/d - (p.2:ℝ)/e| * ((d:ℝ)*(e:ℝ)/(g:ℝ)) := by
      rw [abs_mul,abs_of_nonneg hprod]
    _ ≤ (u/d+v/e) * ((d:ℝ)*(e:ℝ)/(g:ℝ)) :=
      mul_le_mul_of_nonneg_right (center_distance hp) hprod
    _ = _ := by field_simp <;> ring

set_option maxHeartbeats 2500000 in
theorem intersection_measure_le (d e : ℕ) (u v : ℝ) (R : Set ℝ) (p : ℕ × ℕ) :
    volume (intersection d e u v R p) ≤ ENNReal.ofReal (2 * min (u/d) (v/e)) := by
  by_cases h : u/d ≤ v/e
  · rw [min_eq_left h]
    refine (measure_mono (fun _ ht => ht.1.2 : intersection d e u v R p ⊆ gridInterval d p.1 u)).trans_eq ?_
    unfold gridInterval
    rw [Real.volume_Icc]
    congr 1
    ring
  · rw [min_eq_right (le_of_not_ge h)]
    refine (measure_mono Set.inter_subset_right : volume (intersection d e u v R p) ≤
      volume (gridInterval e p.2 v)).trans_eq ?_
    unfold gridInterval
    rw [Real.volume_Icc]
    congr 1
    ring

set_option maxHeartbeats 2500000 in
theorem measure_le_count_mul {d e : ℕ} (hd : 0 < d) (he : 0 < e)
    {u v : ℝ} {R S : Set ℝ}
    (hS : ∀ t ∈ S, t ∈ R ∧ t ∈ Set.Icc (0 : ℝ) 1 ∧
      |(d : ℝ)*t - (round ((d : ℝ)*t) : ℝ)| ≤ u ∧
      |(e : ℝ)*t - (round ((e : ℝ)*t) : ℝ)| ≤ v) :
    volume S ≤ ((pairs d e u v R).card : ℝ≥0∞) * ENNReal.ofReal (2 * min (u/d) (v/e)) := by
  classical
  have hcover : S ⊆ ⋃ p ∈ pairs d e u v R, intersection d e u v R p := by
    intro t ht
    obtain ⟨htR, htI, htD, htE⟩ := hS t ht
    obtain ⟨a, ha, hta⟩ := grid_cover hd htI htD
    obtain ⟨b, hb, htb⟩ := grid_cover he htI htE
    have htP : t ∈ intersection d e u v R (a,b) := ⟨⟨htR,hta⟩,htb⟩
    have hp : (a,b) ∈ pairs d e u v R := by
      unfold pairs
      exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,⟨t,htP⟩⟩
    exact Set.mem_iUnion.mpr ⟨(a,b), Set.mem_iUnion.mpr ⟨hp,htP⟩⟩
  calc
    _ ≤ volume (⋃ p ∈ pairs d e u v R, intersection d e u v R p) := measure_mono hcover
    _ ≤ ∑ p ∈ pairs d e u v R, volume (intersection d e u v R p) :=
      measure_biUnion_finset_le (μ := volume) _ _
    _ ≤ ∑ _p ∈ pairs d e u v R, ENNReal.ofReal (2 * min (u/d) (v/e)) :=
      sum_le_sum (fun p _ => intersection_measure_le d e u v R p)
    _ = _ := by rw [sum_const,nsmul_eq_mul]

/- The weighted overlap integral reduces to a finite count of actual
grid pairs. The hypotheses remain valid after intersecting the mask with
any additional measurable set. -/
set_option maxHeartbeats 2500000 in
theorem weighted_integral_le_count {d e : ℕ} (hd : 0 < d) (he : 0 < e)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) {R W : Set ℝ}
    (hW : MeasurableSet W)
    (hNear : ∀ t ∈ W ∩ Set.Ioc (0 : ℝ) 1, t ∈ R ∧
      |(d : ℝ)*t - (round ((d : ℝ)*t) : ℝ)| ≤ u ∧
      |(e : ℝ)*t - (round ((e : ℝ)*t) : ℝ)| ≤ v) :
    (∫ t in (0:ℝ)..1, W.indicator (fun _ => (1:ℝ)) t) / (u*v)
      ≤ ((pairs d e u v R).card : ℝ) * (2 * min (u/d) (v/e)) / (u*v) := by
  have hμ := measure_le_count_mul hd he (R := R)
    (S := W ∩ Set.Ioc (0:ℝ) 1) (u := u) (v := v) (by
      intro t ht
      obtain ⟨htR,hd,he⟩ := hNear t ht
      exact ⟨htR, ⟨ht.2.1.le,ht.2.2⟩,hd,he⟩)
  have hfin : ((pairs d e u v R).card : ℝ≥0∞) *
      ENNReal.ofReal (2 * min (u/d) (v/e)) ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
  have hmul : 0 ≤ 2 * min (u / (d : ℝ)) (v / (e : ℝ)) :=
    mul_nonneg (by norm_num) (le_min (div_nonneg hu.le (Nat.cast_nonneg d))
      (div_nonneg hv.le (Nat.cast_nonneg e)))
  have hreal := ENNReal.toReal_mono hfin hμ
  have hcast : ((pairs d e u v R).card : ℝ≥0∞).toReal = ((pairs d e u v R).card : ℝ) := by simp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hmul, hcast] at hreal
  apply div_le_div_of_nonneg_right _ (mul_nonneg hu.le hv.le)
  rw [intervalIntegral.integral_of_le zero_le_one,setIntegral_indicator hW,
    setIntegral_const,smul_eq_mul,mul_one]
  simpa only [Measure.real,Set.inter_comm] using hreal

set_option maxHeartbeats 2500000 in
theorem weighted_intersection {d e B u v g : ℝ}
    (hd : 0 < d) (he : 0 < e) (hB : 0 < B) (hu : 0 < u) (hv : 0 < v)
    (hg : 0 < g) (heB : B/2 ≤ e) :
    ((u*B+v*d)/g) * (min (u/d) (v/e) / (u*v)) ≤ 3/g := by
  have h1 : min (u/d) (v/e) ≤ 2*v/B := calc
    _ ≤ v/e := min_le_right _ _
    _ ≤ v/(B/2) := div_le_div_of_nonneg_left hv.le (by positivity) heB
    _ = _ := by field_simp <;> ring
  have h2 : min (u/d) (v/e) ≤ u/d := min_le_left _ _
  have h' : (u*B+v*d) * min (u/d) (v/e) ≤ 3*(u*v) := calc
    _ = (u*B)*min (u/d) (v/e) + (v*d)*min (u/d) (v/e) := by ring
    _ ≤ (u*B)*(2*v/B) + (v*d)*(u/d) := by
      exact add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
        (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = _ := by field_simp <;> ring
  calc
    _ = ((u*B+v*d) * min (u/d) (v/e)) / (g*(u*v)) := by field_simp <;> ring
    _ ≤ (3*(u*v))/(g*(u*v)) := div_le_div_of_nonneg_right h' (by positivity)
    _ = _ := by field_simp <;> ring

/- The common bound on the intersection lengths for all e in a dyadic
block B/2 < e ≤ B, after dividing by the two thresholds. -/
set_option maxHeartbeats 2500000 in
theorem weighted_dyadic_block {d B u v g : ℝ}
    (hd : 0 < d) (hB : 0 < B) (hu : 0 < u) (hv : 0 < v) (hg : 0 < g) :
    ((u*B+v*d)/g) * (2 * min (u/d) (2*v/B) / (u*v)) ≤ 6/g := by
  have h := weighted_intersection (e := B/2) hd (by positivity) hB hu hv hg le_rfl
  rw [show v/(B/2) = 2*v/B by field_simp <;> ring] at h
  calc
    _ = 2 * (((u*B+v*d)/g) * (min (u/d) (2*v/B) / (u*v))) := by ring
    _ ≤ 2 * (3/g) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by ring

set_option maxHeartbeats 2500000 in
noncomputable def window (d : ℕ) (u : ℝ) : Set ℝ :=
  ⋃ a ∈ range (d+1), gridInterval d a u

set_option maxHeartbeats 2500000 in
theorem window_measurable (d : ℕ) (u : ℝ) : MeasurableSet (window d u) := by
  exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun _ => measurableSet_Icc

set_option maxHeartbeats 2500000 in
theorem round_mem_window {d : ℕ} (hd : 0 < d) {t u : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hu : |(d:ℝ)*t - (round ((d:ℝ)*t):ℝ)| ≤ u) :
    t ∈ window d u := by
  obtain ⟨a,ha,hnear⟩ := grid_cover hd ht hu
  exact Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨ha,hnear⟩⟩

set_option maxHeartbeats 2500000 in
theorem measure_to_pair_sum {d e : ℕ} {u v : ℝ} {R S : Set ℝ}
    (hS : S ⊆ (R ∩ window d u) ∩ window e v) :
    volume S ≤ ∑ p ∈ pairs d e u v R, volume (intersection d e u v R p) := by
  classical
  have hcover : S ⊆ ⋃ p ∈ pairs d e u v R, intersection d e u v R p := by
    intro t ht
    obtain ⟨⟨htR,htD⟩,htE⟩ := hS ht
    obtain ⟨a,hta⟩ := Set.mem_iUnion.mp htD
    obtain ⟨ha,htD'⟩ := Set.mem_iUnion.mp hta
    obtain ⟨b,htb⟩ := Set.mem_iUnion.mp htE
    obtain ⟨hb,htE'⟩ := Set.mem_iUnion.mp htb
    have htP : t ∈ intersection d e u v R (a,b) := ⟨⟨htR,htD'⟩,htE'⟩
    have hp : (a,b) ∈ pairs d e u v R := by
      unfold pairs
      exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,⟨t,htP⟩⟩
    exact Set.mem_iUnion.mpr ⟨(a,b),Set.mem_iUnion.mpr ⟨hp,htP⟩⟩
  exact (measure_mono hcover).trans (measure_biUnion_finset_le (μ := volume) _ _)

set_option maxHeartbeats 2500000 in
theorem real_measure_to_pair_sum {d e : ℕ} {u v : ℝ} {R S : Set ℝ}
    (hS : S ⊆ (R ∩ window d u) ∩ window e v) :
    volume.real S ≤ ∑ p ∈ pairs d e u v R, volume.real (intersection d e u v R p) := by
  classical
  let F := pairs d e u v R
  let V := fun p : ℕ × ℕ => volume (intersection d e u v R p)
  have hV (p : ℕ × ℕ) : V p ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (intersection_measure_le d e u v R p)
  have hfin : (∑ p ∈ F, V p) ≠ ⊤ := by
    exact ENNReal.sum_ne_top.mpr (fun p _ => hV p)
  have h := ENNReal.toReal_mono hfin (measure_to_pair_sum hS)
  rw [ENNReal.toReal_sum (fun p _ => hV p)] at h
  exact h

end PacketGridOverlap
end

section

namespace PacketAlignedGrid

/- Equal centers on two grids have a unique common index on the gcd
grid, including the centers at either endpoint. -/
set_option maxHeartbeats 2500000 in
theorem equal_center_indices {d e a b : ℕ} (hd : 0 < d) (he : 0 < e)
    (ha : a ≤ d) (heq : a*e = b*d) :
    let g := Nat.gcd d e
    let q := d/g
    let r := e/g
    ∃ j ≤ g, a = j*q ∧ b = j*r := by
  dsimp only
  let g := Nat.gcd d e
  let q := d/g
  let r := e/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left e hd
  have hgd : g ∣ d := Nat.gcd_dvd_left d e
  have hge : g ∣ e := Nat.gcd_dvd_right d e
  have hq : 0 < q := Nat.div_pos (Nat.le_of_dvd hd hgd) hg
  have hr : 0 < r := Nat.div_pos (Nat.le_of_dvd he hge) hg
  have hqd : q*g = d := Nat.div_mul_cancel hgd
  have hre : r*g = e := Nat.div_mul_cancel hge
  have hc : q.Coprime r := Nat.coprime_div_gcd_div_gcd hg
  have hcross : a*r = b*q := by
    apply mul_right_cancel₀ (show g ≠ 0 from hg.ne')
    simpa only [Nat.mul_assoc,hqd,hre] using heq
  have hqa : q ∣ a := hc.dvd_of_dvd_mul_right (by
    rw [hcross]
    exact ⟨b, Nat.mul_comm _ _⟩)
  have hrb : r ∣ b := hc.symm.dvd_of_dvd_mul_right (by
    rw [← hcross]
    exact ⟨a, Nat.mul_comm _ _⟩)
  let j := a/q
  let k := b/r
  have hA : j*q = a := Nat.div_mul_cancel hqa
  have hB : k*r = b := Nat.div_mul_cancel hrb
  have hjk : j = k := by
    apply mul_right_cancel₀ (show q*r ≠ 0 from (Nat.mul_pos hq hr).ne')
    calc
      _ = a*r := by rw [←Nat.mul_assoc,hA]
      _ = b*q := hcross
      _ = _ := by rw [Nat.mul_comm q r,← Nat.mul_assoc,hB]
  have hqd' : g*q=d := by rwa [Nat.mul_comm]
  have hjg : j ≤ g := calc
    _ ≤ d/q := Nat.div_le_div_right ha
    _ = _ := by rw [←hqd',Nat.mul_div_cancel _ hq]
  exact ⟨j,hjg,hA.symm,by rwa [hjk,hB]⟩

end PacketAlignedGrid
end

section

namespace PacketAlignedExterior

/- An aligned center with integer numerator inherits the exterior distance
bound at the unreduced denominator. The numerator can include any integer
translate of the rational center. -/
set_option maxHeartbeats 2500000 in
theorem outside_cap_distance {n P g : ℕ} {t : ℝ}
    (hn : 0 < n) (hg : 0 < g) (hgP : g ≤ P)
    (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hdeep : ¬ ∃ q a : ℕ, 1 ≤ q ∧ q ≤ P ∧ a ≤ q ∧ Nat.Coprime a q ∧
       |t - (a : ℝ) / (q : ℝ)| ≤ (P : ℝ) / ((q : ℝ) * (n : ℝ)))
    (j : ℤ) :
    (P : ℝ) / ((g : ℝ) * (n : ℝ)) < |t - (j : ℝ) / (g : ℝ)| := by
  have hgR : 0 < (g : ℝ) := by exact_mod_cast hg
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hround := GoldbachVaughan.deep_arc_nearest_integer_distance n P P g t hn hg hgP ht hdeep
  have hsub : |(g : ℝ) * t - (j : ℝ)| = (g : ℝ) * |t - (j : ℝ) / (g : ℝ)| := calc
    _ = |(g : ℝ) * (t - (j : ℝ) / (g : ℝ))| := by
      congr 1
      field_simp
    _ = _ := by rw [abs_mul, abs_of_pos hgR]
  have h := hround.trans_le (round_le ((g : ℝ) * t) j)
  rw [hsub] at h
  apply (div_lt_iff₀ (mul_pos hgR hnR)).mpr
  have h' := (div_lt_iff₀ hnR).mp h
  simpa only [mul_assoc, mul_left_comm, mul_comm] using h'

set_option maxHeartbeats 2500000 in
private theorem reciprocal_bound {n cutoff d e v : ℝ}
    (hn : 0 < n) (hc : 0 < cutoff) (hd : 0 < d) (he : 0 < e)
    (hv : cutoff * e / n ≤ v) :
    1 / (v * d) ≤ n / (cutoff * d * e) := by
  have hden : 0 < cutoff * d * e / n := by positivity
  have hle : cutoff * d * e / n ≤ v * d := calc
    _ = (cutoff * e / n) * d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hv hd.le
  calc
    _ ≤ 1 / (cutoff * d * e / n) := one_div_le_one_div_of_le hden hle
    _ = _ := by field_simp

/- The normalized contribution of a common-center overlap with denominator
g at most P. The steps are g*d and g*e. -/
set_option maxHeartbeats 2500000 in
theorem common_center_factor_outside {n P g : ℕ} {d e t u v : ℝ}
    (hn : 0 < n) (hg : 0 < g) (hgP : g ≤ P)
    (hd : 0 < d) (he : 0 < e) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hdeep : ¬ ∃ q a : ℕ, 1 ≤ q ∧ q ≤ P ∧ a ≤ q ∧ Nat.Coprime a q ∧
       |t - (a : ℝ) / (q : ℝ)| ≤ (P : ℝ) / ((q : ℝ) * (n : ℝ)))
    (j : ℤ)
    (hv : |t - (j : ℝ) / (g : ℝ)| ≤ v / ((g : ℝ) * e)) :
    min (1 / (v * d)) (1 / (u * e)) ≤ (n : ℝ) / ((P : ℝ) * d * e) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hgR : 0 < (g : ℝ) := by exact_mod_cast hg
  have hPR : 0 < (P : ℝ) := by exact_mod_cast hg.trans_le hgP
  have h := (outside_cap_distance hn hg hgP ht hdeep j).trans_le hv
  have hv' : (P : ℝ) * e / (n : ℝ) ≤ v := calc
    _ = ((P : ℝ) / ((g : ℝ) * (n : ℝ))) * ((g : ℝ) * e) := by field_simp <;> ring
    _ ≤ _ := ((lt_div_iff₀ (mul_pos hgR he)).mp h).le
  exact (min_le_left _ _).trans (reciprocal_bound hnR hPR hd he hv')

/- The aligned factor obtained from the natural truncation at step g*e. -/
set_option maxHeartbeats 2500000 in
theorem common_center_factor_truncated {n g d e u v : ℝ}
    (hn : 0 < n) (hg : 0 < g) (hd : 0 < d) (he : 0 < e)
    (hv : g * e / n ≤ v) :
    min (1 / (v * d)) (1 / (u * e)) ≤ n / (g * d * e) :=
  (min_le_left _ _).trans (reciprocal_bound hn hg hd he hv)

end PacketAlignedExterior
end

section

open Finset

namespace PacketDyadicCongruenceBudget

open scoped BigOperators

/- For a fixed larger-grid center and gcd, apply the signed congruence
count to all smaller denominators in a dyadic block. The factor 36/g
includes the normalized length of an intersection. -/
set_option maxHeartbeats 2500000 in
theorem weighted_count {a q g B : ℕ} (hq : 0 < q) (hg : 0 < g) (hB : 0 < B)
    (hBQ : B ≤ 2*(g*q)) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (s : Finset (ℕ × ℤ))
    (hs : ∀ p ∈ s, 1 ≤ p.1 ∧ p.1 ≤ B/g ∧ p.2 ≠ 0 ∧
      p.2.natAbs ≤ ⌊(u*(B:ℝ) + v*((g*q:ℕ):ℝ))/(g:ℝ)⌋₊ ∧
      ((a:ℤ)*(p.1:ℤ) ≡ p.2 [ZMOD (q:ℤ)])) :
    (s.card : ℝ) * (2 * min (u/((g*q:ℕ):ℝ)) (2*v/(B:ℝ)) / (u*v))
      ≤ 36 / (g:ℝ) := by
  let K := (u*(B:ℝ) + v*((g*q:ℕ):ℝ))/(g:ℝ)
  let h := Nat.gcd a q
  let m := q/h
  have hgR : 0 < (g:ℝ) := by exact_mod_cast hg
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have hBR : 0 < (B:ℝ) := by exact_mod_cast hB
  have hD : 0 < ((g*q:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos hg hq
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hh : 0 < h := Nat.gcd_pos_of_pos_right _ hq
  have hhR : 0 < (h:ℝ) := by exact_mod_cast hh
  have hqh : h ∣ q := Nat.gcd_dvd_right _ _
  have hmQ : m*h = q := Nat.div_mul_cancel hqh
  have ht := PacketExteriorCongruence.card_congruence_pairs_le a q (B/g) ⌊K⌋₊ hq s hs
  have hcard : (s.card : ℝ) ≤ 2 * ((⌊K⌋₊/h : ℕ):ℝ) * (((B/g/m : ℕ):ℝ)+1) := by
    exact_mod_cast ht
  have hlo : ((⌊K⌋₊/h : ℕ):ℝ) ≤ K/(h:ℝ) := by
    apply (le_div_iff₀ hhR).mpr
    exact (by exact_mod_cast Nat.div_mul_le_self ⌊K⌋₊ h :
      ((⌊K⌋₊/h : ℕ):ℝ)*(h:ℝ) ≤ (⌊K⌋₊ : ℝ)).trans (Nat.floor_le hK)
  have hM : (B/g/m)*m*g ≤ B :=
    (Nat.mul_le_mul_right g (Nat.div_mul_le_self (B/g) m)).trans
      (Nat.div_mul_le_self B g)
  have hHi : ((B/g/m : ℕ):ℝ) ≤ (B:ℝ)*(h:ℝ)/((g*q:ℕ):ℝ) := by
    apply (le_div_iff₀ hD).mpr
    have hN : (B/g/m)*(g*q) ≤ B*h := calc
      _ = ((B/g/m)*m*g)*h := by rw [← hmQ]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right h hM
    exact_mod_cast hN
  have hBD : (B:ℝ)/((g*q:ℕ):ℝ) ≤ 2 :=
    (div_le_iff₀ hD).mpr (by exact_mod_cast hBQ)
  have hhOne : (1:ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have hshape : (s.card:ℝ) ≤ 6*K := calc
    _ ≤ 2 * ((⌊K⌋₊/h : ℕ):ℝ) * (((B/g/m : ℕ):ℝ)+1) := hcard
    _ ≤ 2*(K/(h:ℝ))*((B:ℝ)*(h:ℝ)/((g*q:ℕ):ℝ)+1) := by gcongr
    _ = 2*K*((B:ℝ)/((g*q:ℕ):ℝ)+1/(h:ℝ)) := by field_simp <;> ring
    _ ≤ 2*K*(2+1) := mul_le_mul_of_nonneg_left
      (add_le_add hBD (by simpa using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hhOne))
      (by positivity)
    _ = _ := by ring
  let w := 2 * min (u/((g*q:ℕ):ℝ)) (2*v/(B:ℝ)) / (u*v)
  have hw : 0 ≤ w := by
    dsimp only [w]
    positivity
  calc
    _ ≤ (6*K)*w := mul_le_mul_of_nonneg_right hshape hw
    _ = 6*(K*w) := by ring
    _ ≤ 6*(6/(g:ℝ)) := mul_le_mul_of_nonneg_left
      (PacketGridOverlap.weighted_dyadic_block hD hBR hu hv hgR) (by norm_num)
    _ = _ := by ring

/- The weighted count for actual pairs of grid cells with fixed first
center a/d, distinct rational centers, and second denominator e in a
dyadic block of upper endpoint B. -/
set_option maxHeartbeats 2500000 in
theorem weighted_grid_pairs {d g a B : ℕ} (hd : 0 < d) (hg : 0 < g)
    (hgd : g ∣ d) (hB : 0 < B) (hBd : B ≤ 2*d) {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) (R : Set ℝ) (s : Finset (ℕ × ℕ))
    (hs : ∀ p ∈ s, 0 < p.1 ∧ p.1 ≤ B ∧ p.1.gcd d = g ∧
      (a,p.2) ∈ PacketGridOverlap.pairs d p.1 u v R ∧ a*p.1 ≠ p.2*d) :
    (s.card : ℝ) * (2 * min (u/(d:ℝ)) (2*v/(B:ℝ)) / (u*v))
      ≤ 36 / (g:ℝ) := by
  classical
  let q := d/g
  have hqd : g*q = d := Nat.mul_div_cancel' hgd
  have hq : 0 < q := Nat.div_pos (Nat.le_of_dvd hd hgd) hg
  have hBq : B ≤ 2*(g*q) := by rwa [hqd]
  let f : ℕ × ℕ → ℕ × ℤ :=
    fun p => (p.1/g, (a:ℤ)*((p.1/g:ℕ):ℤ) - (p.2:ℤ)*(q:ℤ))
  have hSub : ∀ p ∈ s.image f, 1 ≤ p.1 ∧ p.1 ≤ B/g ∧ p.2 ≠ 0 ∧
      p.2.natAbs ≤ ⌊(u*(B:ℝ) + v*((g*q:ℕ):ℝ))/(g:ℝ)⌋₊ ∧
      ((a:ℤ)*(p.1:ℤ) ≡ p.2 [ZMOD (q:ℤ)]) := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨he,heB,hgcd,hpair,hne⟩ := hs x hx
    have hge : g ∣ x.1 := hgcd ▸ Nat.gcd_dvd_left x.1 d
    have hgeEq : (x.1/g)*g = x.1 := Nat.div_mul_cancel hge
    have hqd' : q*g = d := by rwa [Nat.mul_comm]
    have hNZ : (f x).2 ≠ 0 := by
      intro hz
      have hMul : a*(x.1/g) = x.2*q := by
        exact_mod_cast (sub_eq_zero.mp hz)
      apply hne
      calc
        _ = (a*(x.1/g))*g := by rw [Nat.mul_assoc,hgeEq]
        _ = (x.2*q)*g := by rw [hMul]
        _ = _ := by rw [Nat.mul_assoc,hqd']
    have hdist := PacketGridOverlap.cross_difference_le hd he hg hgd hge hpair
    have hAbs : ((f x).2.natAbs : ℝ)
        = |(a:ℝ)*((x.1/g:ℕ):ℝ) - (x.2:ℝ)*(q:ℝ)| := by
      simp only [f,Nat.cast_natAbs,Int.cast_abs,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
    have hNum : (u*(x.1:ℝ) + v*(d:ℝ))/(g:ℝ) ≤
        (u*(B:ℝ) + v*((g*q:ℕ):ℝ))/(g:ℝ) := by
      rw [hqd]
      gcongr
    have hFloor : (f x).2.natAbs ≤ ⌊(u*(B:ℝ) + v*((g*q:ℕ):ℝ))/(g:ℝ)⌋₊ := by
      apply (Nat.le_floor_iff (by positivity)).mpr
      rw [hAbs]
      exact hdist.trans hNum
    have hMod : ((a:ℤ)*((f x).1:ℤ) ≡ (f x).2 [ZMOD (q:ℤ)]) := by
      apply Int.modEq_iff_dvd.mpr
      refine ⟨-(x.2:ℤ),?_⟩
      dsimp [f]
      ring
    exact ⟨Nat.div_pos (Nat.le_of_dvd he hge) hg, Nat.div_le_div_right heB, hNZ, hFloor, hMod⟩
  have hinj : (↑s : Set (ℕ × ℕ)).InjOn f := by
    intro x hx y hy hEq
    have hxd : g ∣ x.1 := (hs x hx).2.2.1 ▸ Nat.gcd_dvd_left x.1 d
    have hyd : g ∣ y.1 := (hs y hy).2.2.1 ▸ Nat.gcd_dvd_left y.1 d
    have hqEq : x.1/g = y.1/g := congrArg Prod.fst hEq
    have heEq : x.1 = y.1 := calc
      _ = (x.1/g)*g := (Nat.div_mul_cancel hxd).symm
      _ = (y.1/g)*g := by rw [hqEq]
      _ = _ := Nat.div_mul_cancel hyd
    have hbEq := congrArg Prod.snd hEq
    change (a:ℤ)*((x.1/g:ℕ):ℤ)-(x.2:ℤ)*(q:ℤ) =
      (a:ℤ)*((y.1/g:ℕ):ℤ)-(y.2:ℤ)*(q:ℤ) at hbEq
    rw [hqEq] at hbEq
    have hbe : (x.2:ℤ)*(q:ℤ) = (y.2:ℤ)*(q:ℤ) := by linarith only [hbEq]
    have hqZ : (q:ℤ) ≠ 0 := by exact_mod_cast hq.ne'
    exact Prod.ext heEq (by exact_mod_cast (mul_right_cancel₀ hqZ hbe))
  have hcard : (s.image f).card = s.card := card_image_of_injOn hinj
  have h := weighted_count hq hg hB hBq hu hv (s.image f) hSub
  rwa [hcard,hqd] at h

end PacketDyadicCongruenceBudget
end

section

open Finset MeasureTheory
open scoped ENNReal

namespace PacketMaskedBlock

set_option maxHeartbeats 2500000 in
noncomputable def selectedCenters (d : ℕ) (R : Set ℝ) : Finset ℕ := by
  classical
  exact (range (d+1)).filter fun a =>
    (R ∩ PacketGridOverlap.gridInterval d a (1/2)).Nonempty

set_option maxHeartbeats 2500000 in
theorem selected_of_pair {d e : ℕ} {u v : ℝ} (hu : u ≤ 1/2) {R : Set ℝ}
    {a b : ℕ} (hp : (a,b) ∈ PacketGridOverlap.pairs d e u v R) :
    a ∈ selectedCenters d R := by
  classical
  unfold PacketGridOverlap.pairs at hp
  obtain ⟨hgrid,t,ht⟩ := mem_filter.mp hp
  have hl := (mem_product.mp hgrid).1
  have hsub : PacketGridOverlap.gridInterval d a u ⊆
      PacketGridOverlap.gridInterval d a (1/2) := by
    have hw := div_le_div_of_nonneg_right hu (Nat.cast_nonneg d)
    apply Set.Icc_subset_Icc <;> linarith
  unfold selectedCenters
  exact mem_filter.mpr ⟨hl, ⟨t,ht.1.1,hsub ht.1.2⟩⟩

set_option maxHeartbeats 2500000 in
noncomputable def nonalignedPairs (d g a B : ℕ) (u v : ℝ) (R : Set ℝ) :
    Finset (ℕ × ℕ) := by
  classical
  exact ((range (B+1)) ×ˢ (range (B+1))).filter fun p =>
    0 < p.1 ∧ p.1 ≤ d ∧ B ≤ 2*p.1 ∧ p.1.gcd d = g ∧
    (a,p.2) ∈ PacketGridOverlap.pairs d p.1 u v R ∧
    a*p.1 ≠ p.2*d

/- Inside a dyadic block of second denominators and for one fixed
resonant center and common divisor, the sum of all actual distinct-center
overlaps, after normalization by the thresholds, is at most 36/g. -/
set_option maxHeartbeats 2500000 in
theorem block_measure {d g a B : ℕ} (hd : 0 < d) (hg : 0 < g) (hgd : g ∣ d)
    (hB : 0 < B) (hBd : B ≤ 2*d) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (R : Set ℝ) :
    ∑ p ∈ nonalignedPairs d g a B u v R,
      volume.real (PacketGridOverlap.intersection d p.1 u v R (a,p.2)) / (u*v)
      ≤ 36 / (g:ℝ) := by
  classical
  let S := nonalignedPairs d g a B u v R
  have hS (p : ℕ × ℕ) (hp : p ∈ S) : 0 < p.1 ∧ p.1 ≤ B ∧
      B ≤ 2*p.1 ∧ p.1.gcd d = g ∧
      (a,p.2) ∈ PacketGridOverlap.pairs d p.1 u v R ∧ a*p.1 ≠ p.2*d := by
    change p ∈ nonalignedPairs d g a B u v R at hp
    unfold nonalignedPairs at hp
    obtain ⟨hgrid,he,_,hdyadic,hgcd,hpair,hne⟩ := mem_filter.mp hp
    have heB := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hgrid).1)
    exact ⟨he,heB,hdyadic,hgcd,hpair,hne⟩
  have hcount := PacketDyadicCongruenceBudget.weighted_grid_pairs hd hg hgd hB hBd
    hu hv R S (by
      intro p hp
      obtain ⟨he,heB,_,hgcd,hpair,hne⟩ := hS p hp
      exact ⟨he,heB,hgcd,hpair,hne⟩)
  let W := 2 * min (u/(d:ℝ)) (2*v/(B:ℝ)) / (u*v)
  have hW (p : ℕ × ℕ) (hp : p ∈ S) :
      volume.real (PacketGridOverlap.intersection d p.1 u v R (a,p.2)) / (u*v) ≤ W := by
    obtain ⟨he,_,hdyadic,_,_,_⟩ := hS p hp
    have heR : (0:ℝ) < p.1 := by exact_mod_cast he
    have hBR : (0:ℝ) < B := by exact_mod_cast hB
    have hdyadicR : (B:ℝ)/2 ≤ p.1 :=
      (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by
        simpa only [mul_comm] using (show (B:ℝ) ≤ 2*(p.1:ℝ) by exact_mod_cast hdyadic))
    have h₀ : 0 ≤ 2*min (u/(d:ℝ)) (v/(p.1:ℝ)) := by positivity
    have hMeasure := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (PacketGridOverlap.intersection_measure_le d p.1 u v R (a,p.2))
    rw [ENNReal.toReal_ofReal h₀] at hMeasure
    have hrad : v/(p.1:ℝ) ≤ 2*v/(B:ℝ) := calc
      _ ≤ v/((B:ℝ)/2) := div_le_div_of_nonneg_left hv.le (by positivity) hdyadicR
      _ = _ := by field_simp
    change _ ≤ 2 * min (u/(d:ℝ)) (2*v/(B:ℝ)) / (u*v)
    refine div_le_div_of_nonneg_right ?_ (mul_nonneg hu.le hv.le)
    exact hMeasure.trans (mul_le_mul_of_nonneg_left (min_le_min le_rfl hrad) (by norm_num))
  calc
    _ ≤ ∑ _p ∈ S, W := sum_le_sum hW
    _ = (S.card:ℝ)*W := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := hcount

set_option maxHeartbeats 2500000 in
noncomputable def allNonaligned (d a : ℕ) (u v : ℝ) (R : Set ℝ) :
    Finset (ℕ × ℕ) := by
  classical
  exact ((range (d+1)) ×ˢ (range (d+1))).filter fun p =>
    0 < p.1 ∧ (a,p.2) ∈ PacketGridOverlap.pairs d p.1 u v R ∧ a*p.1 ≠ p.2*d

/- Summing over the smaller step by its dyadic block and its gcd with d
gives a logarithmic loss for each fixed retained center a/d. -/
set_option maxHeartbeats 2500000 in
theorem per_center_measure {d a : ℕ} (hd : 0 < d) {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) (R : Set ℝ) :
    ∑ p ∈ allNonaligned d a u v R,
      volume.real (PacketGridOverlap.intersection d p.1 u v R (a,p.2)) / (u*v)
      ≤ ∑ g ∈ d.divisors, ((Nat.log 2 d+1:ℕ):ℝ) * (36 / (g:ℝ)) := by
  classical
  let S := allNonaligned d a u v R
  let B := d.divisors ×ˢ range (Nat.log 2 d+1)
  let f : ℕ × ℕ → ℕ × ℕ := fun p => (p.1.gcd d, Nat.log 2 p.1)
  let mass := fun p : ℕ × ℕ =>
    volume.real (PacketGridOverlap.intersection d p.1 u v R (a,p.2)) / (u*v)
  have hS (p : ℕ × ℕ) (hp : p ∈ S) :
      0 < p.1 ∧ p.1 ≤ d ∧
      (a,p.2) ∈ PacketGridOverlap.pairs d p.1 u v R ∧ a*p.1 ≠ p.2*d := by
    change p ∈ allNonaligned d a u v R at hp
    unfold allNonaligned at hp
    obtain ⟨hgrid,he,hpair,hne⟩ := mem_filter.mp hp
    exact ⟨he,Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hgrid).1),hpair,hne⟩
  have hMaps : ∀ p ∈ S, f p ∈ B := by
    intro p hp
    have hpD := (hS p hp).2.1
    refine mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hd.ne'⟩,?_⟩
    change Nat.log 2 p.1 ∈ range (Nat.log 2 d+1)
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hpD))
  have hMass (p : ℕ × ℕ) : 0 ≤ mass p :=
    div_nonneg ENNReal.toReal_nonneg (mul_nonneg hu.le hv.le)
  have hBlock (b : ℕ × ℕ) (hb : b ∈ B) :
      ∑ p ∈ S with f p = b, mass p ≤ 36/(b.1:ℝ) := by
    obtain ⟨hg,hj⟩ := mem_product.mp hb
    have hgd := (Nat.mem_divisors.mp hg).1
    have hg0 : 0 < b.1 := Nat.pos_of_dvd_of_pos hgd hd
    have hjd := Nat.le_of_lt_succ (mem_range.mp hj)
    let top := (2:ℕ)^(b.2+1)
    have htop : 0 < top := by dsimp [top]; positivity
    have hTopD : top ≤ 2*d := calc
      _ = 2*(2:ℕ)^b.2 := by simp [top,pow_succ,Nat.mul_comm]
      _ ≤ 2*(2:ℕ)^Nat.log 2 d := Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by decide : 0 < 2) hjd)
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hd.ne')
    have hsub : S.filter (fun p => f p = b) ⊆
        nonalignedPairs d b.1 a top u v R := by
      intro p hp
      obtain ⟨hp,hKey⟩ := mem_filter.mp hp
      obtain ⟨he,heD,hpair,hne⟩ := hS p hp
      have hge : p.1.gcd d = b.1 := congrArg Prod.fst hKey
      have hje := congrArg Prod.snd hKey
      change Nat.log 2 p.1 = b.2 at hje
      have heTop : p.1 ≤ top := by
        have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) p.1
        rw [hje] at h
        exact h.le
      have hTopE : top ≤ 2*p.1 := by
        have h := Nat.pow_log_le_self 2 he.ne'
        rw [hje] at h
        simpa [top,Nat.mul_comm,pow_succ] using Nat.mul_le_mul_left 2 h
      have hbTop : p.2 ≤ top := by
        unfold PacketGridOverlap.pairs at hpair
        exact (Nat.le_of_lt_succ (mem_range.mp (mem_product.mp (mem_filter.mp hpair).1).2)).trans heTop
      unfold nonalignedPairs
      exact mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le heTop),
          mem_range.mpr (Nat.lt_succ_of_le hbTop)⟩,he,heD,hTopE,hge,hpair,hne⟩
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hMass p)).trans
      (block_measure hd hg0 hgd htop hTopD hu hv R)
  calc
    _ = ∑ b ∈ B, ∑ p ∈ S with f p = b, mass p :=
      (sum_fiberwise_of_maps_to hMaps mass).symm
    _ ≤ ∑ b ∈ B, 36/(b.1:ℝ) := sum_le_sum hBlock
    _ = _ := by
      dsimp only [B]
      rw [sum_product]
      simp only [sum_const,card_range,nsmul_eq_mul]

end PacketMaskedBlock
end

section

open Finset

namespace PacketGcdSummation

set_option maxHeartbeats 2500000 in
theorem divisor_reciprocals {d : ℕ} (hd : 0 < d) :
    ∑ g ∈ d.divisors, (g:ℝ)⁻¹ ≤ 1 + Real.log (d:ℝ) := by
  have hsub : d.divisors ⊆ Finset.Icc 1 d := by
    intro g hg
    have h := (Nat.mem_divisors.mp hg).1
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos h hd, Nat.le_of_dvd hd h⟩
  calc
    _ ≤ ∑ g ∈ Finset.Icc 1 d, (g:ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (harmonic d : ℝ) := by simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
    _ ≤ _ := harmonic_le_one_add_log d

/- Summing by gcd and enlarging each normalized fiber to a square
of divisors costs at most the square of one harmonic sum. -/
set_option maxHeartbeats 2500000 in
theorem gcd_reciprocal_fibers (D : ℕ) (w : ℕ → ℝ) (hw : ∀ g, 0 ≤ w g) :
    (∑ p ∈ (Finset.Icc 1 D ×ˢ Finset.Icc 1 D),
      w (p.1.gcd p.2) /
        (((p.1/(p.1.gcd p.2):ℕ):ℝ) * ((p.2/(p.1.gcd p.2):ℕ):ℝ)))
    ≤ (1 + Real.log (D:ℝ))^2 * ∑ g ∈ Finset.Icc 1 D, w g := by
  classical
  let F := Finset.Icc 1 D ×ˢ Finset.Icc 1 D
  let G := Finset.Icc 1 D
  let gOf : ℕ × ℕ → ℕ := fun p => p.1.gcd p.2
  let value := fun p : ℕ × ℕ => w (gOf p) /
    (((p.1/gOf p:ℕ):ℝ) * ((p.2/gOf p:ℕ):ℝ))
  have hmaps (p : ℕ × ℕ) (hp : p ∈ F) : gOf p ∈ G := by
    obtain ⟨hp₁,hp₂⟩ := mem_product.mp hp
    have hp₁0 : 0 < p.1 := (Finset.mem_Icc.mp hp₁).1
    exact Finset.mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left _ hp₁0,
      (Nat.le_of_dvd hp₁0 (Nat.gcd_dvd_left _ _)).trans (Finset.mem_Icc.mp hp₁).2⟩
  have hFiber (g : ℕ) (hg : g ∈ G) :
      (∑ p ∈ F with gOf p = g, value p) ≤
      w g * (∑ j ∈ Finset.Icc 1 D, (j:ℝ)⁻¹)^2 := by
    let S := F.filter fun p => gOf p = g
    let f : ℕ × ℕ → ℕ × ℕ := fun p => (p.1/g,p.2/g)
    let scaled := fun p : ℕ × ℕ => w g / ((p.1:ℝ)*(p.2:ℝ))
    have hg0 : 0 < g := (Finset.mem_Icc.mp hg).1
    have hv (p : ℕ × ℕ) (hp : p ∈ S) : value p = scaled (f p) := by
      have h := (mem_filter.mp hp).2
      dsimp [value,scaled,f]
      rw [h]
    have hDiv (p : ℕ × ℕ) (hp : p ∈ S) : g ∣ p.1 ∧ g ∣ p.2 := by
      have h := (mem_filter.mp hp).2
      change p.1.gcd p.2 = g at h
      rw [←h]
      exact ⟨Nat.gcd_dvd_left _ _,Nat.gcd_dvd_right _ _⟩
    have hinj : (↑S : Set (ℕ × ℕ)).InjOn f := by
      intro p hp q hq hEq
      have h1 : p.1/g = q.1/g := congrArg Prod.fst hEq
      have h2 : p.2/g = q.2/g := congrArg Prod.snd hEq
      have h1' := congrArg (· *g) h1
      have h2' := congrArg (· *g) h2
      rw [Nat.div_mul_cancel (hDiv p hp).1, Nat.div_mul_cancel (hDiv q hq).1] at h1'
      rw [Nat.div_mul_cancel (hDiv p hp).2, Nat.div_mul_cancel (hDiv q hq).2] at h2'
      exact Prod.ext h1' h2'
    have hsub : S.image f ⊆ F := by
      intro p hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      obtain ⟨h1,h2⟩ := mem_product.mp (mem_filter.mp hq).1
      have hq₁ : 0 < q.1 := (Finset.mem_Icc.mp h1).1
      have hq₂ : 0 < q.2 := (Finset.mem_Icc.mp h2).1
      exact mem_product.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd hq₁ (hDiv q hq).1) hg0,
          (Nat.div_le_self ..).trans (Finset.mem_Icc.mp h1).2⟩,
        Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hq₂ (hDiv q hq).2) hg0,
          (Nat.div_le_self ..).trans (Finset.mem_Icc.mp h2).2⟩⟩
    calc
      _ = ∑ p ∈ S, scaled (f p) := sum_congr rfl hv
      _ = ∑ p ∈ S.image f, scaled p := (sum_image hinj).symm
      _ ≤ ∑ p ∈ F, scaled p := sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => div_nonneg (hw g) (by positivity))
      _ = _ := by
        dsimp only [F,scaled]
        rw [sum_product,pow_two,sum_mul,mul_sum]
        apply sum_congr rfl
        intro a _
        rw [mul_sum,mul_sum]
        apply sum_congr rfl
        intro b _
        simp [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]
  have hH : 0 ≤ ∑ j ∈ Finset.Icc 1 D, (j:ℝ)⁻¹ := sum_nonneg (fun _ _ => by positivity)
  have hHL : (∑ j ∈ Finset.Icc 1 D, (j:ℝ)⁻¹) ≤ 1+Real.log (D:ℝ) := by
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using
      harmonic_le_one_add_log D
  calc
    _ = ∑ g ∈ G, ∑ p ∈ F with gOf p = g, value p :=
      (sum_fiberwise_of_maps_to hmaps value).symm
    _ ≤ ∑ g ∈ G, w g * (∑ j ∈ Finset.Icc 1 D, (j:ℝ)⁻¹)^2 := sum_le_sum hFiber
    _ ≤ ∑ g ∈ G, w g * (1+Real.log (D:ℝ))^2 := sum_le_sum
      (fun g _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH hHL 2) (hw g))
    _ = _ := by rw [←sum_mul,mul_comm]

end PacketGcdSummation
end

section

open Finset

namespace PacketDyadicKernel

set_option maxHeartbeats 2500000 in
noncomputable def radius (j : ℕ) : ℝ := 1 / (2:ℝ)^j

set_option maxHeartbeats 2500000 in
theorem radius_le_half {j : ℕ} (hj : 1 ≤ j) : radius j ≤ 1/2 := by
  unfold radius
  apply one_div_le_one_div_of_le (by norm_num)
  simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj)

set_option maxHeartbeats 2500000 in
theorem radius_ge_truncation {n d j : ℕ} (hd : 0 < d) (hnd : 2*d ≤ n)
    (hj : j ≤ Nat.log 2 (n/d)) :
    (d:ℝ)/(n:ℝ) ≤ radius j := by
  have hdiv : 2 ≤ n/d := (Nat.le_div_iff_mul_le hd).mpr hnd
  have h2 : (2:ℕ)^j ≤ n/d :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) hj).trans
      (Nat.pow_log_le_self 2 (by omega : n/d ≠ 0))
  have hN : (2:ℕ)^j*d ≤ n := (Nat.le_div_iff_mul_le hd).mp h2
  have hnR : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  unfold radius
  apply (div_le_div_iff₀ hnR (by positivity : 0 < (2:ℝ)^j)).mpr
  rw [one_mul, mul_comm]
  exact_mod_cast hN

/- Finite dyadic majorant for the truncated reciprocal distance. -/
set_option maxHeartbeats 2500000 in
theorem majorant {n d : ℕ} (hd : 0 < d) (hnd : 2*d ≤ n) {x : ℝ}
    (hx : 0 ≤ x) (hxhalf : x ≤ 1/2) :
    (if x = 0 then (n:ℝ)/(d:ℝ) else min ((n:ℝ)/(d:ℝ)) (1/x)) ≤
      2 * ∑ j ∈ Finset.Icc 1 (Nat.log 2 (n/d)), if x ≤ radius j then (2:ℝ)^j else 0 := by
  let J := Nat.log 2 (n/d)
  have hdiv : 2 ≤ n/d := (Nat.le_div_iff_mul_le hd).mpr hnd
  have hJ : 1 ≤ J :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : n/d ≠ 0)).mpr (by simpa using hdiv)
  let active := (Finset.Icc 1 J).filter fun j => x ≤ radius j
  have hne : active.Nonempty :=
    ⟨1, mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,hJ⟩, by simpa [radius] using hxhalf⟩⟩
  let j := active.max' hne
  have hj : j ∈ active := max'_mem _ _
  have hjI : j ∈ Finset.Icc 1 J := (mem_filter.mp hj).1
  have hjx : x ≤ radius j := (mem_filter.mp hj).2
  have hcut : (n:ℝ)/(d:ℝ) ≤ 2 * (2:ℝ)^J := by
    have hpow : n/d < (2:ℕ)^(J+1) := Nat.lt_pow_succ_log_self (by decide) _
    have hmul := (Nat.div_lt_iff_lt_mul hd).mp hpow
    apply (div_le_iff₀ (by exact_mod_cast hd : 0 < (d:ℝ))).mpr
    have hM : (n:ℝ) ≤ (2:ℝ)^(J+1)*(d:ℝ) := by exact_mod_cast hmul.le
    simpa [pow_succ,mul_comm,mul_left_comm,mul_assoc] using hM
  have hmin : (if x = 0 then (n:ℝ)/(d:ℝ) else min ((n:ℝ)/(d:ℝ)) (1/x)) ≤
      2 * (2:ℝ)^j := by
    by_cases heq : j = J
    · rw [heq]
      split_ifs
      · exact hcut
      · exact (min_le_left _ _).trans hcut
    · have hnext : x > radius (j+1) := by
        apply lt_of_not_ge
        intro h
        have hjNext : j+1 ∈ active := mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by have := (Finset.mem_Icc.mp hjI).2; omega⟩, h⟩
        have hm := active.le_max' (j+1) hjNext
        change j+1 ≤ j at hm
        omega
      have hx' : 0 < x := (by unfold radius; positivity : 0 < radius (j+1)).trans hnext
      rw [if_neg hx'.ne']
      calc
        _ ≤ 1/x := min_le_right _ _
        _ ≤ 1 / radius (j+1) :=
          one_div_le_one_div_of_le (by unfold radius; positivity) hnext.le
        _ = _ := by simp [radius,pow_succ,mul_comm]
  apply hmin.trans
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  simpa [hjx] using
    (single_le_sum (f := fun j => if x≤radius j then (2:ℝ)^j else 0)
      (fun i _ => by split_ifs <;> positivity) hjI)

set_option maxHeartbeats 2500000 in
noncomputable def progression (d start length : ℕ) (t : ℝ) : ℂ :=
  ∑ j ∈ range length,
    Complex.exp (((2*Real.pi*((start:ℝ)+(j:ℝ))*((d:ℝ)*t):ℝ):ℂ)*Complex.I)

set_option maxHeartbeats 2500000 in
private theorem norm_progression (d start length : ℕ) (t : ℝ) :
    ‖progression d start length t‖ = ‖∑ j ∈ range length,
      Complex.exp (((2*Real.pi*(j:ℝ)*((d:ℝ)*t):ℝ):ℂ)*Complex.I)‖ := by
  unfold progression
  have h (j : ℕ) :
      Complex.exp (((2*Real.pi*((start:ℝ)+(j:ℝ))*((d:ℝ)*t):ℝ):ℂ)*Complex.I) =
      Complex.exp (((2*Real.pi*(start:ℝ)*((d:ℝ)*t):ℝ):ℂ)*Complex.I) *
      Complex.exp (((2*Real.pi*(j:ℝ)*((d:ℝ)*t):ℝ):ℂ)*Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [h,← mul_sum,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]

/- The dyadic majorant for a translated geometric progression of length
at most n/d. -/
set_option maxHeartbeats 2500000 in
theorem progression_majorant {n d : ℕ} (hd : 0 < d) (hnd : 2*d ≤ n)
    (start length : ℕ) (hLength : length ≤ n/d) (t : ℝ) :
    ‖progression d start length t‖ ≤
      2 * ∑ j ∈ Finset.Icc 1 (Nat.log 2 (n/d)),
        if |(d : ℝ)*t - (round ((d : ℝ)*t) : ℝ)| ≤ radius j then (2:ℝ)^j else 0 := by
  let x := |(d:ℝ)*t - (round ((d:ℝ)*t) : ℝ)|
  have hxn : 0 ≤ x := abs_nonneg _
  have hxh : x ≤ 1/2 := abs_sub_round _
  refine (show ‖progression d start length t‖ ≤
     (if x = 0 then (n:ℝ)/(d:ℝ) else min ((n:ℝ)/(d:ℝ)) (1/x)) from ?_).trans
    (majorant hd hnd hxn hxh)
  have hLengthR : (length : ℝ) ≤ (n:ℝ)/(d:ℝ) := by
    apply (le_div_iff₀ (by exact_mod_cast hd : 0 < (d:ℝ))).mpr
    exact_mod_cast (Nat.le_div_iff_mul_le hd).mp hLength
  have hlen : ‖progression d start length t‖ ≤ (n:ℝ)/(d:ℝ) := by
    rw [norm_progression]
    refine (norm_sum_le _ _).trans ?_
    have hterm (j : ℕ) : ‖Complex.exp (((2*Real.pi*(j:ℝ)*((d:ℝ)*t):ℝ):ℂ)*Complex.I)‖ = 1 :=
      Complex.norm_exp_ofReal_mul_I _
    simp_rw [hterm]
    simpa using hLengthR
  split_ifs with hzero
  · exact hlen
  · refine le_min hlen ?_
    rw [norm_progression]
    have hpos : 0 < x := lt_of_le_of_ne hxn (Ne.symm hzero)
    exact (packetApproxGeometricSum_le_inv_twice_round_distance ((d:ℝ)*t) length hpos).trans
      (one_div_le_one_div_of_le hpos (by linarith only [hpos]))

end PacketDyadicKernel
end

section

open Finset MeasureTheory
open scoped ENNReal

namespace PacketMaskedAligned

set_option maxHeartbeats 2500000 in
noncomputable def alignedPairs (d e : ℕ) (u v : ℝ) (R : Set ℝ) : Finset (ℕ × ℕ) :=
  (PacketGridOverlap.pairs d e u v R).filter fun p => p.1*e = p.2*d

set_option maxHeartbeats 2500000 in
private theorem find_common_index {d e : ℕ} (hd : 0 < d) (he : 0 < e) {u v : ℝ}
    (hu : u ≤ 1/2) {R : Set ℝ} {p : ℕ × ℕ}
    (hp : p ∈ alignedPairs d e u v R) :
    let g := d.gcd e
    let q := d/g
    let r := e/g
    ∃ j ∈ PacketMaskedBlock.selectedCenters g R,
      p.1 = j*q ∧ p.2 = j*r ∧
      (p.1:ℝ)/d = (j:ℝ)/g ∧ (p.2:ℝ)/e = (j:ℝ)/g := by
  classical
  let g := d.gcd e
  let q := d/g
  let r := e/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left e hd
  have hgd : g ∣ d := Nat.gcd_dvd_left _ _
  have hge : g ∣ e := Nat.gcd_dvd_right _ _
  obtain ⟨hpair,heq⟩ := mem_filter.mp hp
  unfold PacketGridOverlap.pairs at hpair
  obtain ⟨hgrid,t,ht⟩ := mem_filter.mp hpair
  have ha := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hgrid).1)
  obtain ⟨j,hjg,hja,hjb⟩ := PacketAlignedGrid.equal_center_indices hd he ha heq
  change j ≤ g at hjg
  change p.1 = j*q at hja
  change p.2 = j*r at hjb
  have hD : (d:ℝ) = (q:ℝ)*(g:ℝ) := by exact_mod_cast (Nat.div_mul_cancel hgd).symm
  have hE : (e:ℝ) = (r:ℝ)*(g:ℝ) := by exact_mod_cast (Nat.div_mul_cancel hge).symm
  have hq : 0 < (q:ℝ) := by exact_mod_cast Nat.div_pos (Nat.le_of_dvd hd hgd) hg
  have hr : 0 < (r:ℝ) := by exact_mod_cast Nat.div_pos (Nat.le_of_dvd he hge) hg
  have hgR : 0 < (g:ℝ) := by exact_mod_cast hg
  have haCenter : (p.1:ℝ)/d = (j:ℝ)/g := by
    rw [hja,Nat.cast_mul,hD]
    field_simp
  have hbCenter : (p.2:ℝ)/e = (j:ℝ)/g := by
    rw [hjb,Nat.cast_mul,hE]
    field_simp
  have htOld := ht.1.2
  change (p.1:ℝ)/d-u/d ≤ t ∧ t ≤ (p.1:ℝ)/d+u/d at htOld
  rw [haCenter] at htOld
  have hgdR : (g:ℝ) ≤ d := by exact_mod_cast Nat.le_of_dvd hd hgd
  have hU : u/(d:ℝ) ≤ (1/2)/(g:ℝ) :=
    (div_le_div_of_nonneg_right hu (Nat.cast_nonneg d)).trans
      (div_le_div_of_nonneg_left (by norm_num) hgR hgdR)
  have htNew : t ∈ PacketGridOverlap.gridInterval g j (1/2) :=
    ⟨by linarith [htOld.1], by linarith [htOld.2]⟩
  have hjSel : j ∈ PacketMaskedBlock.selectedCenters g R := by
    unfold PacketMaskedBlock.selectedCenters
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hjg),⟨t,ht.1.1,htNew⟩⟩
  exact ⟨j,hjSel,hja,hjb,haCenter,hbCenter⟩

set_option maxHeartbeats 2500000 in
theorem aligned_card_le_selected {d e : ℕ} (hd : 0 < d) (he : 0 < e)
    {u v : ℝ} (hu : u ≤ 1/2) (R : Set ℝ) :
    (alignedPairs d e u v R).card ≤ (PacketMaskedBlock.selectedCenters (d.gcd e) R).card := by
  let g := d.gcd e
  let q := d/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left e hd
  have hq : 0 < q := Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left _ _)) hg
  let f : ℕ × ℕ → ℕ := fun p => p.1/q
  refine card_le_card_of_injOn f ?_ ?_
  · intro p hp
    obtain ⟨j,hj,hja,_,_,_⟩ := find_common_index hd he hu hp
    change f p ∈ PacketMaskedBlock.selectedCenters g R
    change p.1/q ∈ PacketMaskedBlock.selectedCenters g R
    rwa [hja,Nat.mul_div_cancel _ hq]
  · intro p hp p' hp' hEq
    obtain ⟨j,_,hja,hjb,_,_⟩ := find_common_index hd he hu hp
    obtain ⟨k,_,hka,hkb,_,_⟩ := find_common_index hd he hu hp'
    change p.1/q = p'.1/q at hEq
    rw [hja,hka,Nat.mul_div_cancel _ hq,Nat.mul_div_cancel _ hq] at hEq
    exact Prod.ext (by rw [hja,hka,hEq]) (by rw [hjb,hkb,hEq])

/- An actual aligned pair contributes its ordinary reciprocal kernel
factor after normalization by the two thresholds. -/
set_option maxHeartbeats 2500000 in
theorem aligned_mass {n P d e : ℕ} (hn : 0 < n) (hd : 0 < d) (he : 0 < e)
    {u v : ℝ} (hu : 0 < u) (huhalf : u ≤ 1/2) (hv : 0 < v)
    (hvNatural : (e:ℝ)/(n:ℝ) ≤ v) {R : Set ℝ}
    (hR : ∀ t ∈ R, t ∈ Set.Icc (0 : ℝ) 1 ∧
      ¬ ∃ q a : ℕ, 1 ≤ q ∧ q ≤ P ∧ a ≤ q ∧ Nat.Coprime a q ∧
        |t - (a : ℝ) / (q : ℝ)| ≤ (P : ℝ) / ((q : ℝ) * (n : ℝ)))
    {p : ℕ × ℕ} (hp : p ∈ alignedPairs d e u v R) :
    let g := d.gcd e
    let q := d/g
    let r := e/g
    volume.real (PacketGridOverlap.intersection d e u v R p) / (u*v) ≤
      2/(g:ℝ) * (if g ≤ P then (n:ℝ)/((P:ℝ)*(q:ℝ)*(r:ℝ))
        else (n:ℝ)/((g:ℝ)*(q:ℝ)*(r:ℝ))) := by
  classical
  dsimp only
  let g := d.gcd e
  let q := d/g
  let r := e/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left e hd
  have hgR : 0 < (g:ℝ) := by exact_mod_cast hg
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hgd : g ∣ d := Nat.gcd_dvd_left _ _
  have hge : g ∣ e := Nat.gcd_dvd_right _ _
  have hq : 0 < (q:ℝ) := by exact_mod_cast Nat.div_pos (Nat.le_of_dvd hd hgd) hg
  have hr : 0 < (r:ℝ) := by exact_mod_cast Nat.div_pos (Nat.le_of_dvd he hge) hg
  have hD : (d:ℝ) = (g:ℝ)*(q:ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hgd).symm
  have hE : (e:ℝ) = (g:ℝ)*(r:ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hge).symm
  have hpos : 0 ≤ 2 * min (u/(d:ℝ)) (v/(e:ℝ)) := by positivity
  have hmu := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (PacketGridOverlap.intersection_measure_le d e u v R p)
  rw [ENNReal.toReal_ofReal hpos] at hmu
  have hLe1 : 2*min (u/(d:ℝ)) (v/(e:ℝ))/(u*v) ≤ 2/(g:ℝ)*(1/(v*(q:ℝ))) := calc
    _ ≤ (2*(u/(d:ℝ)))/(u*v) := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
        (mul_nonneg hu.le hv.le)
    _ = _ := by rw [hD]; field_simp
  have hLe2 : 2*min (u/(d:ℝ)) (v/(e:ℝ))/(u*v) ≤ 2/(g:ℝ)*(1/(u*(r:ℝ))) := calc
    _ ≤ (2*(v/(e:ℝ)))/(u*v) := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
        (mul_nonneg hu.le hv.le)
    _ = _ := by rw [hE]; field_simp
  have hLe : 2*min (u/(d:ℝ)) (v/(e:ℝ))/(u*v)
      ≤ 2/(g:ℝ)*min (1/(v*(q:ℝ))) (1/(u*(r:ℝ))) := by
    by_cases h : 1/(v*(q:ℝ)) ≤ 1/(u*(r:ℝ))
    · simpa only [min_eq_left h] using hLe1
    · simpa only [min_eq_right (le_of_not_ge h)] using hLe2
  refine (div_le_div_of_nonneg_right hmu (mul_nonneg hu.le hv.le)).trans (hLe.trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change min (1/(v*(q:ℝ))) (1/(u*(r:ℝ))) ≤
    if g ≤ P then (n:ℝ)/((P:ℝ)*(q:ℝ)*(r:ℝ)) else (n:ℝ)/((g:ℝ)*(q:ℝ)*(r:ℝ))
  by_cases hgP : g ≤ P
  · rw [if_pos hgP]
    obtain ⟨j,_,_,_,_,hbCenter⟩ := find_common_index hd he huhalf hp
    have hpair := (mem_filter.mp hp).1
    unfold PacketGridOverlap.pairs at hpair
    obtain ⟨_,t,ht⟩ := mem_filter.mp hpair
    obtain ⟨htI,htO⟩ := hR t ht.1.1
    have hvT := ht.2
    change (p.2:ℝ)/e-v/e ≤ t ∧ t ≤ (p.2:ℝ)/e+v/e at hvT
    rw [hbCenter,hE] at hvT
    have hvAbs : |t - (j:ℝ)/(g:ℝ)| ≤ v/((g:ℝ)*(r:ℝ)) :=
      abs_le.mpr ⟨by linarith [hvT.1], by linarith [hvT.2]⟩
    exact PacketAlignedExterior.common_center_factor_outside hn hg hgP hq hr htI htO
      (j:ℤ) (by simpa using hvAbs)
  · rw [if_neg hgP]
    rw [hE] at hvNatural
    exact PacketAlignedExterior.common_center_factor_truncated hnR hgR hq hr hvNatural

end PacketMaskedAligned
end

section

open Finset MeasureTheory

namespace PacketMixtureBridge

set_option maxHeartbeats 2500000 in
noncomputable def windowTerm (p : Σ _ : ℕ, ℕ) (t : ℝ) : ℝ :=
  (PacketGridOverlap.window p.1 (PacketDyadicKernel.radius p.2)).indicator
    (fun _ => (1:ℝ)) t / PacketDyadicKernel.radius p.2

set_option maxHeartbeats 2500000 in
def indices (n D : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.Icc 1 D).sigma fun d => Finset.Icc 1 (Nat.log 2 (n/d))

set_option maxHeartbeats 2500000 in
noncomputable def pairSet (R : Set ℝ) (p q : Σ _ : ℕ, ℕ) : Set ℝ :=
  (R ∩ PacketGridOverlap.window p.1 (PacketDyadicKernel.radius p.2)) ∩
    PacketGridOverlap.window q.1 (PacketDyadicKernel.radius q.2)

set_option maxHeartbeats 2500000 in
noncomputable def pairTerm (R : Set ℝ) (p q : Σ _ : ℕ, ℕ) (t : ℝ) : ℝ :=
  (pairSet R p q).indicator (fun _ => (1:ℝ)) t /
    (PacketDyadicKernel.radius p.2 * PacketDyadicKernel.radius q.2)

set_option maxHeartbeats 2500000 in
private theorem windowTerm_nonneg (p : Σ _ : ℕ, ℕ) (t : ℝ) :
    0 ≤ windowTerm p t :=
  div_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) t)
    (by unfold PacketDyadicKernel.radius; positivity)

set_option maxHeartbeats 2500000 in
private theorem term_le_window {d : ℕ} (hd : 0 < d) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) (j : ℕ) :
    (if |(d:ℝ)*t - (round ((d:ℝ)*t):ℝ)| ≤ PacketDyadicKernel.radius j
      then (2:ℝ)^j else 0) ≤ windowTerm ⟨d,j⟩ t := by
  split_ifs with h
  · have hm := PacketGridOverlap.round_mem_window hd ht h
    unfold windowTerm
    rw [Set.indicator_of_mem hm]
    simp [PacketDyadicKernel.radius]
  · exact windowTerm_nonneg _ _

set_option maxHeartbeats 2500000 in
private theorem pairTerm_eq (R : Set ℝ) (p q : Σ _ : ℕ, ℕ) (t : ℝ) :
    pairTerm R p q t = R.indicator (fun x => windowTerm p x * windowTerm q x) t := by
  by_cases hR : t ∈ R
  · by_cases hp : t ∈ PacketGridOverlap.window p.1 (PacketDyadicKernel.radius p.2)
    · by_cases hq : t ∈ PacketGridOverlap.window q.1 (PacketDyadicKernel.radius q.2)
      · simp [pairTerm,pairSet,windowTerm,hR,hp,hq,div_mul_div_comm]
      · simp [pairTerm,pairSet,windowTerm,hR,hp,hq]
    · simp [pairTerm,pairSet,windowTerm,hR,hp]
  · simp [pairTerm,pairSet,windowTerm,hR]

set_option maxHeartbeats 2500000 in
private theorem sum_pairTerm (R : Set ℝ) (F : Finset (Σ _ : ℕ, ℕ)) (t : ℝ) :
    (∑ p ∈ F, ∑ q ∈ F, pairTerm R p q t) =
      R.indicator (fun x => (∑ p ∈ F, windowTerm p x)^2) t := by
  classical
  by_cases ht : t ∈ R
  · simp_rw [pairTerm_eq, Set.indicator_of_mem ht]
    rw [sq, sum_mul]
    apply sum_congr rfl
    intro p _
    rw [mul_sum]
  · simp [pairTerm_eq,ht]

set_option maxHeartbeats 2500000 in
private theorem pairTerm_integrable {R : Set ℝ} (hR : MeasurableSet R)
    (p q : Σ _ : ℕ, ℕ) : IntervalIntegrable (pairTerm R p q) volume 0 1 := by
  have hPair : MeasurableSet (pairSet R p q) :=
    (hR.inter (PacketGridOverlap.window_measurable ..)).inter
      (PacketGridOverlap.window_measurable ..)
  have hi : IntervalIntegrable ((pairSet R p q).indicator (fun _ => (1:ℝ))) volume 0 1 :=
    ⟨intervalIntegrable_const.1.indicator hPair,intervalIntegrable_const.2.indicator hPair⟩
  change IntervalIntegrable (fun t => (pairSet R p q).indicator (fun _ => (1:ℝ)) t /
    (PacketDyadicKernel.radius p.2 * PacketDyadicKernel.radius q.2)) volume 0 1
  simpa only [div_eq_mul_inv,mul_comm] using
    hi.const_mul (PacketDyadicKernel.radius p.2 * PacketDyadicKernel.radius q.2)⁻¹

set_option maxHeartbeats 2500000 in
private theorem integral_pairTerm {R : Set ℝ} (hR : MeasurableSet R) (p q : Σ _ : ℕ, ℕ) :
    (∫ t in (0:ℝ)..1, pairTerm R p q t) =
      volume.real (pairSet R p q ∩ Set.Ioc (0:ℝ) 1) /
        (PacketDyadicKernel.radius p.2 * PacketDyadicKernel.radius q.2) := by
  have hPair : MeasurableSet (pairSet R p q) :=
    (hR.inter (PacketGridOverlap.window_measurable ..)).inter
      (PacketGridOverlap.window_measurable ..)
  unfold pairTerm
  simp only [div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_of_le zero_le_one,
    setIntegral_indicator hPair,setIntegral_const,smul_eq_mul,mul_one,Set.inter_comm]

set_option maxHeartbeats 2500000 in
private theorem pointwise_sum_integrable {α : Type*} (F : Finset α) {f : α → ℝ → ℝ}
    (hf : ∀ a ∈ F, IntervalIntegrable (f a) volume 0 1) :
    IntervalIntegrable (fun t => ∑ a ∈ F, f a t) volume 0 1 := by
  have hEq : (fun t => ∑ a ∈ F, f a t) = ∑ a ∈ F, f a := by
    funext t
    rw [Finset.sum_apply]
  rw [hEq]
  exact IntervalIntegrable.sum F hf

set_option maxHeartbeats 2500000 in
private theorem integral_pairSum {R : Set ℝ} (hR : MeasurableSet R) (F : Finset (Σ _ : ℕ, ℕ)) :
    (∫ t in (0:ℝ)..1, ∑ p ∈ F, ∑ q ∈ F, pairTerm R p q t) =
      ∑ p ∈ F, ∑ q ∈ F, volume.real (pairSet R p q ∩ Set.Ioc (0:ℝ) 1) /
        (PacketDyadicKernel.radius p.2 * PacketDyadicKernel.radius q.2) := by
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro p _
    rw [intervalIntegral.integral_finsetSum (fun q _ => pairTerm_integrable hR p q)]
    exact sum_congr rfl (fun q _ => integral_pairTerm hR p q)
  · intro p _
    exact pointwise_sum_integrable F (fun q _ => pairTerm_integrable hR p q)

/- The squared norm of a progression mixture on any measurable mask
is controlled by the sum of normalized grid-overlap volumes. -/
set_option maxHeartbeats 2500000 in
theorem energy_through_pair_windows {ι : Type*} {n D : ℕ}
    (hCut : ∀ d ∈ Finset.Icc 1 D, 2*d ≤ n)
    (I : ℕ → Finset ι) (start length : ℕ → ι → ℕ)
    (c : ℕ → ι → ℂ) (W : ℝ) (hW : 0 ≤ W)
    (hlength : ∀ d ∈ Finset.Icc 1 D, ∀ i ∈ I d, length d i ≤ n/d)
    (hcoef : ∀ d ∈ Finset.Icc 1 D, (∑ i ∈ I d, ‖c d i‖) ≤ W)
    (R : Set ℝ) (hR : MeasurableSet R) :
    let F := indices n D
    (∫ t in (0:ℝ)..1, R.indicator (fun x =>
      ‖∑ d ∈ Finset.Icc 1 D, ∑ i ∈ I d,
        c d i * PacketDyadicKernel.progression d (start d i) (length d i) x‖^2) t)
      ≤ (2*W)^2 * ∑ p ∈ F, ∑ q ∈ F,
        volume.real (pairSet R p q ∩ Set.Ioc (0:ℝ) 1) /
          (PacketDyadicKernel.radius p.2 * PacketDyadicKernel.radius q.2) := by
  classical
  let F := indices n D
  let mix := fun t => ∑ d ∈ Finset.Icc 1 D, ∑ i ∈ I d,
    c d i * PacketDyadicKernel.progression d (start d i) (length d i) t
  let M := fun t => ∑ p ∈ F, windowTerm p t
  let Di := fun d t => ∑ j ∈ Finset.Icc 1 (Nat.log 2 (n/d)), windowTerm ⟨d,j⟩ t
  have hM (t : ℝ) : 0 ≤ M t := sum_nonneg (fun p _ => windowTerm_nonneg p t)
  have hDi (d : ℕ) (t : ℝ) : 0 ≤ Di d t := sum_nonneg (fun j _ => windowTerm_nonneg ⟨d,j⟩ t)
  have hx (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : ‖mix t‖ ≤ (2*W)*M t := by
    calc
      _ ≤ ∑ d ∈ Finset.Icc 1 D, ∑ i ∈ I d,
          ‖c d i‖ * ‖PacketDyadicKernel.progression d (start d i) (length d i) t‖ := by
        unfold mix
        refine (norm_sum_le _ _).trans (sum_le_sum (fun d _ => ?_))
        simpa only [norm_mul] using (norm_sum_le (I d)
          (fun i => c d i * PacketDyadicKernel.progression d (start d i) (length d i) t))
      _ ≤ ∑ d ∈ Finset.Icc 1 D, ∑ i ∈ I d, ‖c d i‖*(2*Di d t) := by
        apply sum_le_sum
        intro d hd
        have hd0 : 0 < d := lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hd).1
        exact sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left
          ((PacketDyadicKernel.progression_majorant hd0 (hCut d hd) (start d i) (length d i)
            (hlength d hd i hi) t).trans (mul_le_mul_of_nonneg_left
              (sum_le_sum (fun j _ => term_le_window hd0 ht j)) (by norm_num))) (norm_nonneg _))
      _ ≤ ∑ d ∈ Finset.Icc 1 D, W*(2*Di d t) := by
        apply sum_le_sum
        intro d hd
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (hcoef d hd)
          (mul_nonneg (by norm_num) (hDi d t))
      _ = _ := by
        unfold M F indices
        rw [Finset.sum_sigma,mul_sum]
        apply sum_congr rfl
        intro d _
        dsimp [Di]
        ring
  have hmixC : Continuous mix := by
    unfold mix PacketDyadicKernel.progression
    fun_prop
  have hiMix : IntervalIntegrable (R.indicator (fun t => ‖mix t‖^2)) volume 0 1 := by
    have hi := (hmixC.norm.pow 2).intervalIntegrable (μ := volume) (0:ℝ) 1
    exact ⟨hi.1.indicator hR,hi.2.indicator hR⟩
  have hiEach (p : Σ _ : ℕ, ℕ) : IntervalIntegrable (fun t => ∑ q ∈ F, pairTerm R p q t) volume 0 1 := by
    exact pointwise_sum_integrable F (fun q _ => pairTerm_integrable hR p q)
  have hiF : IntervalIntegrable (fun t => ∑ p ∈ F, ∑ q ∈ F, pairTerm R p q t) volume 0 1 := by
    exact pointwise_sum_integrable F (fun p _ => hiEach p)
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      R.indicator (fun x => ‖mix x‖^2) t ≤
        (2*W)^2 * (∑ p ∈ F, ∑ q ∈ F, pairTerm R p q t) := by
    rw [sum_pairTerm]
    by_cases htR : t ∈ R
    · simp only [Set.indicator_of_mem htR]
      change ‖mix t‖^2 ≤ (2*W)^2 * M t ^ 2
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hx t ht) 2
    · simp only [Set.indicator_of_notMem htR,mul_zero,le_rfl]
  have h := intervalIntegral.integral_mono_on zero_le_one hiMix
    (hiF.const_mul ((2*W)^2)) hpoint
  rw [intervalIntegral.integral_const_mul,integral_pairSum hR F] at h
  exact h

set_option maxHeartbeats 2500000 in
noncomputable def cellCost (R : Set ℝ) (p q : Σ _ : ℕ, ℕ) : ℝ :=
  ∑ centers ∈ PacketGridOverlap.pairs p.1 q.1
      (PacketDyadicKernel.radius p.2) (PacketDyadicKernel.radius q.2) (R ∩ Set.Ioc (0:ℝ) 1),
    volume.real (PacketGridOverlap.intersection p.1 q.1
      (PacketDyadicKernel.radius p.2) (PacketDyadicKernel.radius q.2) (R ∩ Set.Ioc (0:ℝ) 1) centers) /
      (PacketDyadicKernel.radius p.2 * PacketDyadicKernel.radius q.2)

set_option maxHeartbeats 2500000 in
theorem pair_volume_le_cellCost (R : Set ℝ) (p q : Σ _ : ℕ, ℕ) :
    volume.real (pairSet R p q ∩ Set.Ioc (0:ℝ) 1) /
      (PacketDyadicKernel.radius p.2 * PacketDyadicKernel.radius q.2) ≤ cellCost R p q := by
  have h := PacketGridOverlap.real_measure_to_pair_sum
    (R := R ∩ Set.Ioc (0:ℝ) 1) (S := pairSet R p q ∩ Set.Ioc (0:ℝ) 1)
    (d := p.1) (e := q.1)
    (u := PacketDyadicKernel.radius p.2) (v := PacketDyadicKernel.radius q.2) (by
      intro t ht
      exact ⟨⟨⟨ht.1.1.1,ht.2⟩,ht.1.1.2⟩, ht.1.2⟩)
  unfold cellCost
  rw [← sum_div]
  exact div_le_div_of_nonneg_right h (by unfold PacketDyadicKernel.radius; positivity)

/- The masked progression energy reduces to the sum over actual retained
grid-cell pairs, with explicit reciprocal threshold weights. -/
set_option maxHeartbeats 2500000 in
theorem energy_through_cells {ι : Type*} {n D : ℕ}
    (hCut : ∀ d ∈ Finset.Icc 1 D, 2*d ≤ n)
    (I : ℕ → Finset ι) (start length : ℕ → ι → ℕ)
    (c : ℕ → ι → ℂ) (W : ℝ) (hW : 0 ≤ W)
    (hlength : ∀ d ∈ Finset.Icc 1 D, ∀ i ∈ I d, length d i ≤ n/d)
    (hcoef : ∀ d ∈ Finset.Icc 1 D, (∑ i ∈ I d, ‖c d i‖) ≤ W)
    (R : Set ℝ) (hR : MeasurableSet R) :
    let F := indices n D
    (∫ t in (0:ℝ)..1, R.indicator (fun x =>
      ‖∑ d ∈ Finset.Icc 1 D, ∑ i ∈ I d,
        c d i * PacketDyadicKernel.progression d (start d i) (length d i) x‖^2) t)
      ≤ (2*W)^2 * ∑ p ∈ F, ∑ q ∈ F, cellCost R p q := by
  classical
  refine (energy_through_pair_windows hCut I start length c W hW hlength hcoef R hR).trans ?_
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum fun p _ => sum_le_sum fun q _ => pair_volume_le_cellCost R p q)
    (sq_nonneg _)

end PacketMixtureBridge
end

section

open Finset MeasureTheory

namespace PacketMaskedStep

set_option maxHeartbeats 2500000 in
noncomputable def distinctPairs (d e : ℕ) (u v : ℝ) (R : Set ℝ) : Finset (ℕ × ℕ) :=
  (PacketGridOverlap.pairs d e u v R).filter fun p => p.1*e ≠ p.2*d

/- Sum all distinct-center overlaps at a fixed larger step. Each source
pair is assigned to its retained center on the larger grid. -/
set_option maxHeartbeats 2500000 in
theorem distinct_measure_larger_step {d : ℕ} (hd : 0 < d) {u v : ℝ}
    (hu : 0 < u) (huhalf : u ≤ 1/2) (hv : 0 < v) (R : Set ℝ) :
    (∑ e ∈ Finset.Icc 1 d, ∑ ab ∈ distinctPairs d e u v R,
      volume.real (PacketGridOverlap.intersection d e u v R ab) / (u*v))
    ≤ ((PacketMaskedBlock.selectedCenters d R).card:ℝ) *
      ∑ g ∈ d.divisors, ((Nat.log 2 d+1:ℕ):ℝ) * (36/(g:ℝ)) := by
  classical
  let S := (Finset.Icc 1 d).sigma fun e => distinctPairs d e u v R
  let T := (PacketMaskedBlock.selectedCenters d R).sigma
    fun a => PacketMaskedBlock.allNonaligned d a u v R
  let f : (Σ _ : ℕ, ℕ × ℕ) → (Σ _ : ℕ, ℕ × ℕ) :=
    fun p => ⟨p.2.1,(p.1,p.2.2)⟩
  let mass := fun p : (Σ _ : ℕ, ℕ × ℕ) =>
    volume.real (PacketGridOverlap.intersection d p.2.1 u v R (p.1,p.2.2)) / (u*v)
  have hsub : S.image f ⊆ T := by
    intro p hp
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
    obtain ⟨he,hzPair⟩ := mem_sigma.mp hz
    unfold distinctPairs at hzPair
    obtain ⟨hPair,hne⟩ := mem_filter.mp hzPair
    have hSel := PacketMaskedBlock.selected_of_pair huhalf hPair
    have hzGrid := hPair
    unfold PacketGridOverlap.pairs at hzGrid
    have hb := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp (mem_filter.mp hzGrid).1).2)
    have hED := (Finset.mem_Icc.mp he).2
    have he0 : 0 < z.1 := (Finset.mem_Icc.mp he).1
    have hT : (z.1,z.2.2) ∈ PacketMaskedBlock.allNonaligned d z.2.1 u v R := by
      unfold PacketMaskedBlock.allNonaligned
      exact mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hED),
          mem_range.mpr (Nat.lt_succ_of_le (hb.trans hED))⟩,he0,hPair,hne⟩
    exact mem_sigma.mpr ⟨hSel,hT⟩
  have hinj : (↑S : Set (Σ _ : ℕ, ℕ × ℕ)).InjOn f := by
    intro x _ y _ h
    have h' := congrArg f h
    simpa [f] using h'
  calc
    _ = ∑ p ∈ S, mass (f p) := by
      dsimp only [S,mass,f]
      rw [sum_sigma']
    _ = ∑ p ∈ S.image f, mass p := (sum_image hinj).symm
    _ ≤ ∑ p ∈ T, mass p := sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => div_nonneg ENNReal.toReal_nonneg (mul_nonneg hu.le hv.le))
    _ = ∑ a ∈ PacketMaskedBlock.selectedCenters d R,
        ∑ p ∈ PacketMaskedBlock.allNonaligned d a u v R,
          volume.real (PacketGridOverlap.intersection d p.1 u v R (a,p.2)) / (u*v) := by
      dsimp only [T,mass]
      rw [sum_sigma']
    _ ≤ ∑ _a ∈ PacketMaskedBlock.selectedCenters d R,
        ∑ g ∈ d.divisors, ((Nat.log 2 d+1:ℕ):ℝ)*(36/(g:ℝ)) :=
      sum_le_sum (fun _ _ => PacketMaskedBlock.per_center_measure hd hu hv R)
    _ = _ := by rw [sum_const,nsmul_eq_mul]

end PacketMaskedStep
end

section

open Finset MeasureTheory

namespace PacketPressureGlue

set_option maxHeartbeats 2500000 in
noncomputable def count (R : Set ℝ) (d : ℕ) : ℝ :=
  ((PacketMaskedBlock.selectedCenters d R).card : ℝ)

set_option maxHeartbeats 2500000 in
noncomputable def overlapMass (d e : ℕ) (u v : ℝ) (R : Set ℝ) (p : ℕ × ℕ) : ℝ :=
  volume.real (PacketGridOverlap.intersection d e u v R p) / (u*v)

set_option maxHeartbeats 2500000 in
noncomputable def alignedStep (d e : ℕ) (u v : ℝ) (R : Set ℝ) : ℝ :=
  ∑ p ∈ PacketMaskedAligned.alignedPairs d e u v R, overlapMass d e u v R p

set_option maxHeartbeats 2500000 in
noncomputable def distinctStep (d e : ℕ) (u v : ℝ) (R : Set ℝ) : ℝ :=
  ∑ p ∈ PacketMaskedStep.distinctPairs d e u v R, overlapMass d e u v R p

set_option maxHeartbeats 2500000 in
private theorem overlapMass_nonneg {d e : ℕ} {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (R : Set ℝ) (p : ℕ × ℕ) : 0 ≤ overlapMass d e u v R p :=
  div_nonneg ENNReal.toReal_nonneg (mul_nonneg hu hv)

set_option maxHeartbeats 2500000 in
private theorem alignedStep_nonneg {d e : ℕ} {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (R : Set ℝ) : 0 ≤ alignedStep d e u v R :=
  sum_nonneg (fun p _ => overlapMass_nonneg hu hv R p)

set_option maxHeartbeats 2500000 in
private theorem distinctStep_nonneg {d e : ℕ} {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (R : Set ℝ) : 0 ≤ distinctStep d e u v R :=
  sum_nonneg (fun p _ => overlapMass_nonneg hu hv R p)

set_option maxHeartbeats 2500000 in
theorem cellCost_eq_aligned_add_distinct (R : Set ℝ) (p q : Σ _ : ℕ, ℕ) :
    PacketMixtureBridge.cellCost R p q =
      alignedStep p.1 q.1 (PacketDyadicKernel.radius p.2) (PacketDyadicKernel.radius q.2)
        (R ∩ Set.Ioc (0:ℝ) 1) +
      distinctStep p.1 q.1 (PacketDyadicKernel.radius p.2) (PacketDyadicKernel.radius q.2)
        (R ∩ Set.Ioc (0:ℝ) 1) := by
  classical
  unfold PacketMixtureBridge.cellCost alignedStep distinctStep PacketMaskedAligned.alignedPairs
    PacketMaskedStep.distinctPairs overlapMass
  rw [sum_filter_add_sum_filter_not]

set_option maxHeartbeats 2500000 in
noncomputable def alignedWeight (n P : ℕ) (R : Set ℝ) (g : ℕ) : ℝ :=
  count R g * (2*(n:ℝ)) / ((g:ℝ)*((max P g:ℕ):ℝ))

set_option maxHeartbeats 2500000 in
theorem alignedWeight_nonneg (n P : ℕ) (R : Set ℝ) (g : ℕ) :
    0 ≤ alignedWeight n P R g := by unfold alignedWeight count; positivity

set_option maxHeartbeats 2500000 in
theorem alignedStep_bound {n P d e : ℕ} (hn : 0 < n) (hd : 0 < d) (he : 0 < e)
    {u v : ℝ} (hu : 0 < u) (huhalf : u ≤ 1/2) (hv : 0 < v)
    (hvNatural : (e:ℝ)/(n:ℝ) ≤ v) {R : Set ℝ}
    (hR : ∀ t ∈ R, t ∈ Set.Icc (0 : ℝ) 1 ∧
      ¬ ∃ q a : ℕ, 1 ≤ q ∧ q ≤ P ∧ a ≤ q ∧ Nat.Coprime a q ∧
        |t - (a : ℝ) / (q : ℝ)| ≤ (P : ℝ) / ((q : ℝ) * (n : ℝ))) :
    let g := d.gcd e
    alignedStep d e u v R ≤
      alignedWeight n P R g / (((d/g:ℕ):ℝ) * ((e/g:ℕ):ℝ)) := by
  classical
  let g := d.gcd e
  let q := d/g
  let r := e/g
  let S := PacketMaskedAligned.alignedPairs d e u v R
  let K := (2/(g:ℝ)) * ((n:ℝ)/(((max P g:ℕ):ℝ)*(q:ℝ)*(r:ℝ)))
  have hK : 0 ≤ K := by unfold K; positivity
  have hC := PacketMaskedAligned.aligned_card_le_selected hd he (v := v) huhalf R
  have hCW : (S.card:ℝ) ≤ count R g := by
    unfold count
    exact_mod_cast hC
  have hterm (p : ℕ × ℕ) (hp : p ∈ S) : overlapMass d e u v R p ≤ K := by
    have h := PacketMaskedAligned.aligned_mass hn hd he hu huhalf hv hvNatural hR hp
    by_cases hgP : g ≤ P
    · simpa [K,overlapMass,hgP,max_eq_left hgP,g,q,r] using h
    · have hPg : P ≤ g := le_of_not_ge hgP
      simpa [K,overlapMass,hgP,max_eq_right hPg,g,q,r] using h
  change _ ≤ alignedWeight n P R g / ((q:ℝ)*(r:ℝ))
  calc
    _ ≤ ∑ _p ∈ S, K := sum_le_sum hterm
    _ = (S.card:ℝ)*K := by rw [sum_const,nsmul_eq_mul]
    _ ≤ count R g * K := mul_le_mul_of_nonneg_right hCW hK
    _ = _ := by unfold K alignedWeight; ring

set_option maxHeartbeats 2500000 in
private noncomputable def windowMass (R : Set ℝ) (p q : Σ _ : ℕ, ℕ) : ℝ :=
  volume.real (PacketMixtureBridge.pairSet R p q ∩ Set.Ioc (0:ℝ) 1) /
    (PacketDyadicKernel.radius p.2 * PacketDyadicKernel.radius q.2)

set_option maxHeartbeats 2500000 in
private theorem windowMass_nonneg (R : Set ℝ) (p q : Σ _ : ℕ, ℕ) :
    0 ≤ windowMass R p q :=
  div_nonneg ENNReal.toReal_nonneg (by unfold PacketDyadicKernel.radius; positivity)

set_option maxHeartbeats 2500000 in
private theorem windowMass_comm (R : Set ℝ) (p q : Σ _ : ℕ, ℕ) :
    windowMass R p q = windowMass R q p := by
  have hSet : PacketMixtureBridge.pairSet R p q = PacketMixtureBridge.pairSet R q p := by
    unfold PacketMixtureBridge.pairSet
    ext t
    simp only [Set.mem_inter_iff]
    tauto
  unfold windowMass
  rw [hSet,mul_comm]

set_option maxHeartbeats 2500000 in
private theorem count_half {α : Type*} (F : Finset α) (step : α → ℕ) (V : α → α → ℝ)
    (hV : ∀ p q, 0 ≤ V p q) (hSym : ∀ p q, V p q = V q p) :
    (∑ p ∈ F, ∑ q ∈ F, V p q) ≤
      2 * ∑ p ∈ F, ∑ q ∈ F with step q ≤ step p, V p q := by
  classical
  let lower := fun p q => if step q ≤ step p then V p q else 0
  have hpoint (p q : α) : V p q ≤ lower p q + lower q p := by
    by_cases h : step q ≤ step p
    · rw [show lower p q = V p q by simp [lower,h]]
      exact le_add_of_nonneg_right (by unfold lower; split_ifs <;> simp [hV])
    · have h' : step p ≤ step q := by omega
      rw [show lower p q = 0 by simp [lower,h],
        show lower q p = V q p by simp [lower,h'],zero_add,hSym p q]
  have hswap : (∑ p ∈ F, ∑ q ∈ F, lower q p) =
      ∑ p ∈ F, ∑ q ∈ F, lower p q := sum_comm
  calc
    _ ≤ ∑ p ∈ F, ∑ q ∈ F, (lower p q + lower q p) :=
      sum_le_sum (fun p _ => sum_le_sum (fun q _ => hpoint p q))
    _ = _ := by
      simp only [sum_add_distrib,hswap,two_mul]
      simp [lower,sum_filter]

set_option maxHeartbeats 2500000 in
theorem energy_in_one_orientation {ι : Type*} {n D : ℕ}
    (hCut : ∀ d ∈ Finset.Icc 1 D, 2*d ≤ n)
    (I : ℕ → Finset ι) (start length : ℕ → ι → ℕ)
    (c : ℕ → ι → ℂ) (W : ℝ) (hW : 0 ≤ W)
    (hlength : ∀ d ∈ Finset.Icc 1 D, ∀ i ∈ I d, length d i ≤ n/d)
    (hcoef : ∀ d ∈ Finset.Icc 1 D, (∑ i ∈ I d, ‖c d i‖) ≤ W)
    (R : Set ℝ) (hR : MeasurableSet R) :
    let F := PacketMixtureBridge.indices n D
    (∫ t in (0:ℝ)..1, R.indicator (fun x =>
      ‖∑ d ∈ Finset.Icc 1 D, ∑ i ∈ I d,
        c d i * PacketDyadicKernel.progression d (start d i) (length d i) x‖^2) t)
      ≤ (2*W)^2 * (2*∑ p ∈ F, ∑ q ∈ F with q.1 ≤ p.1,
          PacketMixtureBridge.cellCost R p q) := by
  classical
  let F := PacketMixtureBridge.indices n D
  refine (PacketMixtureBridge.energy_through_pair_windows hCut I start length c W hW
    hlength hcoef R hR).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have h := count_half F Sigma.fst (windowMass R) (windowMass_nonneg R) (windowMass_comm R)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact sum_le_sum (fun p _ => sum_le_sum fun q _ => PacketMixtureBridge.pair_volume_le_cellCost R p q)

set_option maxHeartbeats 2500000 in
def levels (n d : ℕ) : Finset ℕ := Finset.Icc 1 (Nat.log 2 (n/d))

set_option maxHeartbeats 2500000 in
private theorem levels_subset (n d : ℕ) : levels n d ⊆ Finset.Icc 1 (Nat.log 2 n) := by
  intro j hj
  have h := Finset.mem_Icc.mp hj
  exact Finset.mem_Icc.mpr ⟨h.1,h.2.trans (Nat.log_mono_right (Nat.div_le_self n d))⟩

set_option maxHeartbeats 2500000 in
private theorem levels_constant (n d : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    (∑ _j ∈ levels n d, z) ≤ (Nat.log 2 n:ℝ)*z := by
  calc
    _ ≤ ∑ _j ∈ Finset.Icc 1 (Nat.log 2 n), z :=
      sum_le_sum_of_subset_of_nonneg (levels_subset n d) (fun _ _ _ => hz)
    _ = _ := by simp [sum_const,nsmul_eq_mul,Nat.card_Icc]

set_option maxHeartbeats 2500000 in
private theorem radius_positive (j : ℕ) : 0 < PacketDyadicKernel.radius j := by
  unfold PacketDyadicKernel.radius
  positivity

set_option maxHeartbeats 2500000 in
private theorem indices_filter_le {n d D : ℕ} (hdD : d ≤ D) :
    (PacketMixtureBridge.indices n D).filter (fun q => q.1 ≤ d)
      = PacketMixtureBridge.indices n d := by
  ext q
  simp only [PacketMixtureBridge.indices,mem_filter,mem_sigma,Finset.mem_Icc]
  omega

set_option maxHeartbeats 2500000 in
private theorem lift_constant_steps {n D : ℕ} (X : ℕ → ℕ → ℝ) (hX : ∀ d e, 0 ≤ X d e) :
    (∑ p ∈ PacketMixtureBridge.indices n D, ∑ q ∈ PacketMixtureBridge.indices n D, X p.1 q.1)
    ≤ (Nat.log 2 n:ℝ)^2 * ∑ d ∈ Finset.Icc 1 D, ∑ e ∈ Finset.Icc 1 D, X d e := by
  classical
  let J : ℝ := Nat.log 2 n
  let B := Finset.Icc 1 D
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hInner (d : ℕ) :
      ∑ q ∈ PacketMixtureBridge.indices n D, X d q.1 ≤ J*(∑ e ∈ B, X d e) := by
    calc
      _ = ∑ e ∈ B, ∑ _j ∈ levels n e, X d e := by
        dsimp [PacketMixtureBridge.indices,B,levels]
        rw [Finset.sum_sigma]
      _ ≤ ∑ e ∈ B, J*(X d e) := sum_le_sum (fun e _ => levels_constant n e (hX d e))
      _ = _ := by rw [mul_sum]
  calc
    _ = ∑ d ∈ B, ∑ _j ∈ levels n d, ∑ q ∈ PacketMixtureBridge.indices n D, X d q.1 := by
      change (∑ p ∈ PacketMixtureBridge.indices n D,
        (fun p => ∑ q ∈ PacketMixtureBridge.indices n D, X p.1 q.1) p) = _
      unfold PacketMixtureBridge.indices
      dsimp only [B,levels]
      rw [Finset.sum_sigma]
    _ ≤ ∑ d ∈ B, ∑ _j ∈ levels n d, J*(∑ e ∈ B, X d e) :=
      sum_le_sum (fun d _ => sum_le_sum fun _ _ => hInner d)
    _ ≤ ∑ d ∈ B, J*(J*(∑ e ∈ B, X d e)) := sum_le_sum (fun d _ =>
      levels_constant n d (mul_nonneg hJ (sum_nonneg fun e _ => hX d e)))
    _ = _ := by
      change _ = J^2 * ∑ d ∈ B, ∑ e ∈ B, X d e
      rw [mul_sum]
      exact sum_congr rfl (fun d _ => by ring)

set_option maxHeartbeats 2500000 in
theorem aligned_windows_profile {n P D : ℕ} (hn : 0 < n) (hDN : 2*D ≤ n) {R : Set ℝ}
    (hR : ∀ t ∈ R, t ∈ Set.Icc (0:ℝ) 1 ∧
      ¬ ∃ q a : ℕ, 1 ≤ q ∧ q ≤ P ∧ a ≤ q ∧ Nat.Coprime a q ∧
        |t - (a : ℝ) / (q : ℝ)| ≤ (P : ℝ) / ((q : ℝ) * (n : ℝ))) :
    let F := PacketMixtureBridge.indices n D
    (∑ p ∈ F, ∑ q ∈ F with q.1 ≤ p.1,
      alignedStep p.1 q.1 (PacketDyadicKernel.radius p.2) (PacketDyadicKernel.radius q.2) R)
      ≤ (Nat.log 2 n:ℝ)^2 * ((1+Real.log (D:ℝ))^2 *
          ∑ g ∈ Finset.Icc 1 D, alignedWeight n P R g) := by
  classical
  let F := PacketMixtureBridge.indices n D
  let A := fun p q : Σ _ : ℕ, ℕ =>
    alignedStep p.1 q.1 (PacketDyadicKernel.radius p.2) (PacketDyadicKernel.radius q.2) R
  let X := fun d e : ℕ =>
    alignedWeight n P R (d.gcd e) /
      (((d/d.gcd e:ℕ):ℝ) * ((e/d.gcd e:ℕ):ℝ))
  have hA0 (p q : Σ _ : ℕ, ℕ) : 0 ≤ A p q :=
    alignedStep_nonneg (radius_positive p.2).le (radius_positive q.2).le R
  have hX (d e : ℕ) : 0 ≤ X d e := div_nonneg
    (alignedWeight_nonneg n P R (d.gcd e)) (by positivity)
  have hBound (p q : Σ _ : ℕ, ℕ) (hp : p ∈ F) (hq : q ∈ F) :
      A p q ≤ X p.1 q.1 := by
    have hp' := mem_sigma.mp hp
    have hq' := mem_sigma.mp hq
    have hpd := Finset.mem_Icc.mp hp'.1
    have hqd := Finset.mem_Icc.mp hq'.1
    have hq2 : 2*q.1 ≤ n := by omega
    exact alignedStep_bound hn hpd.1 hqd.1
      (radius_positive p.2) (PacketDyadicKernel.radius_le_half (Finset.mem_Icc.mp hp'.2).1)
      (radius_positive q.2) (PacketDyadicKernel.radius_ge_truncation hqd.1 hq2
        (Finset.mem_Icc.mp hq'.2).2) hR
  change (∑ p ∈ F, ∑ q ∈ F with q.1 ≤ p.1, A p q) ≤ _
  calc
    _ ≤ ∑ p ∈ F, ∑ q ∈ F, A p q := sum_le_sum (fun p _ =>
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun q _ _ => hA0 p q))
    _ ≤ ∑ p ∈ F, ∑ q ∈ F, X p.1 q.1 :=
      sum_le_sum (fun p hp => sum_le_sum (fun q hq => hBound p q hp hq))
    _ ≤ (Nat.log 2 n:ℝ)^2 * ∑ d ∈ Finset.Icc 1 D, ∑ e ∈ Finset.Icc 1 D, X d e :=
      lift_constant_steps X hX
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [← Finset.sum_product' (Finset.Icc 1 D) (Finset.Icc 1 D) X]
      exact PacketGcdSummation.gcd_reciprocal_fibers D (alignedWeight n P R)
        (alignedWeight_nonneg n P R)

set_option maxHeartbeats 2500000 in
noncomputable def distinctWeight (R : Set ℝ) (d : ℕ) : ℝ :=
  count R d * ∑ g ∈ d.divisors, ((Nat.log 2 d+1:ℕ):ℝ)*(36/(g:ℝ))

set_option maxHeartbeats 2500000 in
theorem distinctWeight_nonneg (R : Set ℝ) (d : ℕ) : 0 ≤ distinctWeight R d := by
  unfold distinctWeight count
  exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun g _ => by positivity)

set_option maxHeartbeats 2500000 in
theorem distinct_windows_profile (n D : ℕ) (R : Set ℝ) :
    let F := PacketMixtureBridge.indices n D
    (∑ p ∈ F, ∑ q ∈ F with q.1 ≤ p.1,
      distinctStep p.1 q.1 (PacketDyadicKernel.radius p.2) (PacketDyadicKernel.radius q.2) R)
      ≤ (Nat.log 2 n:ℝ)^2 * ∑ d ∈ Finset.Icc 1 D, distinctWeight R d := by
  classical
  let F := PacketMixtureBridge.indices n D
  let A := fun d e j k => distinctStep d e (PacketDyadicKernel.radius j) (PacketDyadicKernel.radius k) R
  let J := Finset.Icc 1 (Nat.log 2 n)
  let C : ℝ := Nat.log 2 n
  have hC : 0 ≤ C := by unfold C; positivity
  have hA0 (d e j k : ℕ) : 0 ≤ A d e j k :=
    distinctStep_nonneg (radius_positive j).le (radius_positive k).le R
  have hBound (d j k : ℕ) (hd : 0 < d) (hj : 1 ≤ j) :
      ∑ e ∈ Finset.Icc 1 d, A d e j k ≤ distinctWeight R d :=
    PacketMaskedStep.distinct_measure_larger_step hd (radius_positive j)
      (PacketDyadicKernel.radius_le_half hj) (radius_positive k) R
  have hOne (d j : ℕ) (hd : 0 < d) (hj : 1 ≤ j) :
      ∑ e ∈ Finset.Icc 1 d, ∑ k ∈ levels n e, A d e j k ≤ C*distinctWeight R d := by
    calc
      _ ≤ ∑ e ∈ Finset.Icc 1 d, ∑ k ∈ J, A d e j k := sum_le_sum
        (fun e _ => sum_le_sum_of_subset_of_nonneg (levels_subset n e) (fun k _ _ => hA0 d e j k))
      _ = ∑ k ∈ J, ∑ e ∈ Finset.Icc 1 d, A d e j k := sum_comm
      _ ≤ ∑ _k ∈ J, distinctWeight R d := sum_le_sum (fun k _ => hBound d j k hd hj)
      _ = _ := by simp [C,J,sum_const,nsmul_eq_mul,Nat.card_Icc]
  change (∑ p ∈ F, ∑ q ∈ F with q.1 ≤ p.1, A p.1 q.1 p.2 q.2) ≤ _
  calc
    _ = ∑ d ∈ Finset.Icc 1 D, ∑ j ∈ levels n d,
        ∑ e ∈ Finset.Icc 1 d, ∑ k ∈ levels n e, A d e j k := by
      unfold F PacketMixtureBridge.indices at *
      rw [Finset.sum_sigma]
      apply sum_congr rfl
      intro d hd
      apply sum_congr rfl
      intro j _
      have hF : (PacketMixtureBridge.indices n D).filter (fun q => q.1 ≤ d)
          = PacketMixtureBridge.indices n d := indices_filter_le (Finset.mem_Icc.mp hd).2
      change ∑ q ∈ (PacketMixtureBridge.indices n D).filter (fun q => q.1 ≤ d), A d q.1 j q.2 = _
      rw [hF]
      unfold PacketMixtureBridge.indices
      rw [Finset.sum_sigma] <;> rfl
    _ ≤ ∑ d ∈ Finset.Icc 1 D, ∑ _j ∈ levels n d, C*distinctWeight R d :=
      sum_le_sum (fun d hd => sum_le_sum (fun j hj =>
        hOne d j (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hj).1))
    _ ≤ ∑ d ∈ Finset.Icc 1 D, C*(C*distinctWeight R d) :=
      sum_le_sum (fun d _ => levels_constant n d
        (mul_nonneg hC (distinctWeight_nonneg R d)))
    _ = _ := by
      change _ = C^2 * ∑ d ∈ Finset.Icc 1 D, distinctWeight R d
      rw [mul_sum]
      exact sum_congr rfl (fun d _ => by ring)

/- The finite masked energy bound in terms of retained center counts.
Its two sums involve only the grid cardinalities and scalar weights. -/
set_option maxHeartbeats 2500000 in
theorem energy_le_center_profile {ι : Type*} {n P D : ℕ} (hn : 0 < n) (hDN : 2*D ≤ n)
    (I : ℕ → Finset ι) (start length : ℕ → ι → ℕ)
    (c : ℕ → ι → ℂ) (W : ℝ) (hW : 0 ≤ W)
    (hlength : ∀ d ∈ Finset.Icc 1 D, ∀ i ∈ I d, length d i ≤ n/d)
    (hcoef : ∀ d ∈ Finset.Icc 1 D, (∑ i ∈ I d, ‖c d i‖) ≤ W)
    (R : Set ℝ) (hR : MeasurableSet R)
    (hExt : ∀ t ∈ R, ¬ ∃ q a : ℕ, 1 ≤ q ∧ q ≤ P ∧ a ≤ q ∧ Nat.Coprime a q ∧
      |t - (a : ℝ) / (q : ℝ)| ≤ (P : ℝ) / ((q : ℝ) * (n : ℝ))) :
    let R₀ := R ∩ Set.Ioc (0:ℝ) 1
    (∫ t in (0:ℝ)..1, R.indicator (fun x =>
      ‖∑ d ∈ Finset.Icc 1 D, ∑ i ∈ I d,
        c d i * PacketDyadicKernel.progression d (start d i) (length d i) x‖^2) t)
      ≤ (2*W)^2 * (2 * ((Nat.log 2 n:ℝ)^2 *
        ((1+Real.log (D:ℝ))^2 * (∑ g ∈ Finset.Icc 1 D, alignedWeight n P R₀ g) +
          ∑ d ∈ Finset.Icc 1 D, distinctWeight R₀ d))) := by
  classical
  let F := PacketMixtureBridge.indices n D
  let R₀ := R ∩ Set.Ioc (0:ℝ) 1
  have hCut : ∀ d ∈ Finset.Icc 1 D, 2*d ≤ n := by
    intro d hd
    exact (Nat.mul_le_mul_left 2 (Finset.mem_Icc.mp hd).2).trans hDN
  refine (energy_in_one_orientation hCut I start length c W hW hlength hcoef R hR).trans ?_
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (sq_nonneg _)
  have hR₀ : ∀ t ∈ R₀, t ∈ Set.Icc (0:ℝ) 1 ∧
      ¬ ∃ q a : ℕ, 1 ≤ q ∧ q ≤ P ∧ a ≤ q ∧ Nat.Coprime a q ∧
        |t - (a : ℝ) / (q : ℝ)| ≤ (P : ℝ) / ((q : ℝ) * (n : ℝ)) := by
    intro t ht
    exact ⟨⟨ht.2.1.le,ht.2.2⟩,hExt t ht.1⟩
  have ha := aligned_windows_profile hn hDN hR₀
  have hb := distinct_windows_profile n D R₀
  simp_rw [cellCost_eq_aligned_add_distinct,sum_add_distrib]
  rw [mul_add]
  exact add_le_add ha hb

end PacketPressureGlue
end



open MeasureTheory

namespace PacketExteriorGrid

noncomputable section

set_option maxHeartbeats 2500000 in
theorem volumeReal_packetTailRegion_eq_integral (m : ℕ) (c : ℝ) :
    volume.real (packetTailRegion m c) =
      ∫ t in (0 : ℝ)..1, (Set.indicator {t | c < dyadicCosineSum m t} (fun _ => (1 : ℝ))) t := by
  let A : Set ℝ := {t | c < dyadicCosineSum m t}
  have hc : Continuous (dyadicCosineSum m) := by unfold dyadicCosineSum; fun_prop
  have hA : MeasurableSet A := (isOpen_lt continuous_const hc).measurableSet
  change volume.real (Set.Icc (0 : ℝ) 1 ∩ A) =
    ∫ t in (0 : ℝ)..1, A.indicator (fun _ => (1 : ℝ)) t
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← integral_Icc_eq_integral_Ioc, setIntegral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]

set_option maxHeartbeats 2500000 in
theorem volumeReal_packetTailRegion_le_of_moment (m : ℕ) (c : ℝ) {σ M : ℝ} (hσ : 0 ≤ σ)
    (hMoment : (∫ t in (0 : ℝ)..1, Real.exp (σ * dyadicCosineSum m t)) ≤ M) :
    volume.real (packetTailRegion m c) ≤ Real.exp (-σ * c) * M := by
  rw [volumeReal_packetTailRegion_eq_integral]
  let A : Set ℝ := {t | c < dyadicCosineSum m t}
  have hc : Continuous (dyadicCosineSum m) := by unfold dyadicCosineSum; fun_prop
  have hA : MeasurableSet A := (isOpen_lt continuous_const hc).measurableSet
  have hI : IntervalIntegrable (A.indicator (fun _ => (1:ℝ))) volume (0:ℝ) 1 :=
    ⟨intervalIntegrable_const.1.indicator hA, intervalIntegrable_const.2.indicator hA⟩
  have hE : Continuous (fun t => Real.exp (-σ*c) * Real.exp (σ * dyadicCosineSum m t)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul hc))
  change (∫ t in (0 : ℝ)..1, A.indicator (fun _ => (1 : ℝ)) t) ≤ Real.exp (-σ*c) * M
  calc
    _ ≤ ∫ t in (0:ℝ)..1, Real.exp (-σ*c) * Real.exp (σ * dyadicCosineSum m t) := by
      apply intervalIntegral.integral_mono_on (by norm_num) hI (hE.intervalIntegrable ..)
      intro t _
      by_cases ht : t ∈ A
      · rw [Set.indicator_of_mem ht, ← Real.exp_add]
        apply Real.one_le_exp_iff.mpr
        change c < dyadicCosineSum m t at ht
        nlinarith only [mul_nonneg hσ (sub_nonneg.mpr ht.le)]
      · rw [Set.indicator_of_notMem ht]
        positivity
    _ ≤ _ := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left hMoment (Real.exp_pos _).le

end

end PacketExteriorGrid


/- The doubling and finite packet identities adapt Li2O0577's quarter-tail proof
in the verified Taskc47543a5f4a9f338db5e8f4e module, Apache-2.0.
Source: https://github.com/Li2O0577/goldbach-proofs/blob/8285b92609f89df7c3cbc8aba5ec45b5e0f7f3ae/research/checkpoint/packet-deep-late-levels/ChildPreview.lean
The proof is based on the published sibling Task9974518ebdca14f0f1ac313b.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/e7edc638783613411eb99e35a1eb7215d27b25e7/lean/Conjectures/Cuts/Task9974518ebdca14f0f1ac313b.lean
A sharper rational two-harmonic supersolution gives the extended height threshold here. -/

namespace PacketMediumLowerPressure
noncomputable section
open Real Finset
set_option maxHeartbeats 2500000 in
private theorem pairHalves (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ t in (0:ℝ)..1, f t) = ∫ t in (0:ℝ)..(1/2), f t + f (t+1/2) := by
  have hs : Continuous (fun t : ℝ => f (t+1/2)) := hf.comp (continuous_id.add continuous_const)
  rw [intervalIntegral.integral_add (hf.intervalIntegrable ..) (hs.intervalIntegrable ..),
    intervalIntegral.integral_comp_add_right]
  norm_num only [zero_add, show (1/2:ℝ)+1/2 = 1 by norm_num]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable ..) (hf.intervalIntegrable ..)).symm

set_option maxHeartbeats 2500000 in
private theorem scaleHalf (g : ℝ → ℝ) :
    (∫ t in (0:ℝ)..(1/2), g (2*t)) = (1/2) * ∫ t in (0:ℝ)..1, g t := by
  rw [intervalIntegral.integral_comp_mul_left g (by norm_num : (2:ℝ) ≠ 0)]
  norm_num

set_option maxHeartbeats 2500000 in
private theorem doublePeriod (g : ℝ → ℝ) (hc : Continuous g) (hp : Function.Periodic g 1) :
    (∫ t in (0:ℝ)..1, g (2*t)) = ∫ t in (0:ℝ)..1, g t := by
  have hd : Continuous (fun t : ℝ => g (2*t)) := hc.comp (continuous_const.mul continuous_id)
  rw [pairHalves _ hd]
  simp only [show ∀ t : ℝ, 2*(t+1/2) = 2*t+1 by intro t; ring, show ∀ y : ℝ, g (y+1) = g y from hp]
  rw [intervalIntegral.integral_add (hd.intervalIntegrable ..) (hd.intervalIntegrable ..), scaleHalf]
  ring

set_option maxHeartbeats 2500000 in
private def series (m : ℕ) (t : ℝ) := ∑ j ∈ Finset.range m, Real.cos (2*Real.pi*(2:ℝ)^j*t)
set_option maxHeartbeats 2500000 in
private def packet (m : ℕ) (t : ℝ) := ∑ j ∈ Finset.range m, Real.cos (2*Real.pi*(2:ℝ)^(j+1)*t)

set_option maxHeartbeats 2500000 in
private theorem periodSeries (m : ℕ) : Function.Periodic (series m) 1 := by
  intro t
  unfold series
  apply Finset.sum_congr rfl
  intro j _
  have heq : 2*Real.pi*(2:ℝ)^j*(t+1) = 2*Real.pi*(2:ℝ)^j*t + ((2^j:ℕ):ℝ)*(2*Real.pi) := by
    push_cast
    ring
  rw [heq, Real.cos_add_nat_mul_two_pi]

set_option maxHeartbeats 2500000 in
private theorem seriesSucc (m : ℕ) (t : ℝ) :
    series (m+1) t = Real.cos (2*Real.pi*t) + series m (2*t) := by
  unfold series
  rw [Finset.sum_range_succ']
  simp only [pow_zero, mul_one]
  rw [add_comm (∑ j ∈ Finset.range m, _) _]
  apply congrArg (fun u : ℝ => Real.cos (2*Real.pi*t) + u)
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [pow_succ]
  ring

set_option maxHeartbeats 2500000 in
private def wave (t : ℝ) := cos (2*Real.pi*t)
set_option maxHeartbeats 2500000 in
private def parameter : ℝ := 13 / 20
set_option maxHeartbeats 2500000 in
private def d : ℝ := 1377 / 10000
set_option maxHeartbeats 2500000 in
private def c : ℝ := 1603 / 1000000
set_option maxHeartbeats 2500000 in
private def rate : ℝ := 14447 / 12500
set_option maxHeartbeats 2500000 in
private def ratio : ℝ := 1 / 90
set_option maxHeartbeats 2500000 in
private def coefficient (k : ℕ) : ℝ := parameter ^ k / (k.factorial : ℝ)

set_option maxHeartbeats 2500000 in
private theorem coefficient_nonneg (k : ℕ) : 0 ≤ coefficient k := by
  unfold coefficient parameter
  positivity

set_option maxHeartbeats 2500000 in
private theorem coefficient_step (k : ℕ) (hk : 5 ≤ k) :
    coefficient (k + 2) ≤ coefficient k * ratio := by
  let f : ℝ := ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)
  have hf : 0 < f := by dsimp [f]; positivity
  have hfac : (k + 2).factorial = (k + 2) * ((k + 1) * k.factorial) := by
    show (k + 1 + 1).factorial = (k + 2) * ((k + 1) * k.factorial)
    rw [Nat.factorial_succ (k+1), Nat.factorial_succ k]
  have heq : coefficient (k + 2) = coefficient k * (parameter ^ 2 / f) := by
    unfold coefficient
    rw [hfac, Nat.cast_mul, Nat.cast_mul, pow_add]
    have hkpos : 0 < (k.factorial : ℝ) := by positivity
    have h1 : 0 < ((k+1 : ℕ):ℝ) := by positivity
    have h2 : 0 < ((k+2 : ℕ):ℝ) := by positivity
    dsimp only [f]
    field_simp [hkpos.ne', h1.ne', h2.ne']
  have h1 : (6 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 6 ≤ k + 1 by omega)
  have h2 : (7 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 7 ≤ k + 2 by omega)
  have hf42 : (42 : ℝ) ≤ f := by
    change (42 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)
    calc
      (42 : ℝ) = 7 * 6 := by norm_num
      _ ≤ _ := mul_le_mul h2 h1 (by norm_num) (by positivity)
  rw [heq]
  apply mul_le_mul_of_nonneg_left _ (coefficient_nonneg k)
  apply (div_le_iff₀ hf).2
  calc
    parameter ^ 2 ≤ ratio * 42 := by norm_num [parameter, ratio]
    _ ≤ ratio * f := mul_le_mul_of_nonneg_left hf42 (by norm_num [ratio])

set_option maxHeartbeats 2500000 in
private theorem coefficient_geometric (k : ℕ) (hk : 5 ≤ k) (n : ℕ) :
    coefficient (k + 2*n) ≤ coefficient k * ratio^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show k+2*(n+1) = (k+2*n)+2 by omega, pow_succ, ← mul_assoc]
    exact (coefficient_step (k+2*n) (by omega)).trans
      (mul_le_mul_of_nonneg_right ih (by norm_num [ratio]))

set_option maxHeartbeats 2500000 in
private theorem tail_geometric (k j : ℕ) (hk : 5 ≤ k) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hs : Summable (fun n : ℕ => coefficient (k+2*n) * u^(j+n))) :
    (∑' n : ℕ, coefficient (k+2*n) * u^(j+n)) ≤
      u^j * (coefficient k * (1-ratio)⁻¹) := by
  have hsum : HasSum (fun n : ℕ => (u^j * coefficient k) * ratio^n)
      ((u^j * coefficient k) * (1-ratio)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num [ratio]) (by norm_num [ratio])).mul_left _
  have hbound (n : ℕ) : coefficient (k+2*n) * u^(j+n) ≤ (u^j*coefficient k)*ratio^n := by
    have hup : u^(j+n) ≤ u^j := by
      rw [pow_add]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (pow_le_one₀ hu0 hu1) (pow_nonneg hu0 j)
    calc
      _ ≤ (coefficient k*ratio^n)*u^j :=
        mul_le_mul (coefficient_geometric k hk n) hup (pow_nonneg hu0 _) (by
          exact mul_nonneg (coefficient_nonneg k) (pow_nonneg (by norm_num [ratio]) _))
      _ = _ := by ring
  rw [← mul_assoc]
  exact (hs.tsum_le_tsum hbound hsum.summable).trans_eq hsum.tsum_eq

set_option maxHeartbeats 2500000 in
private theorem squared_nonneg_le_one {z : ℝ} (hz : |z| ≤ 1) : z^2 ≤ 1 := by
  rw [← sq_abs]
  simpa only [one_pow] using (pow_le_pow_left₀ (abs_nonneg z) hz 2)

set_option maxHeartbeats 2500000 in
private theorem cosh_poly {z : ℝ} (hz : |z| ≤ 1) :
    Real.cosh (parameter*z) ≤
      1 + parameter^2/2*z^2 + parameter^4/24*(z^2)^2 + (z^2)^3/9000 := by
  let u := z^2
  let f (n : ℕ) := coefficient (2*n) * u^n
  have hf (n : ℕ) : (parameter*z)^(2*n) / ((2*n).factorial:ℝ) = f n := by
    dsimp only [f, coefficient, u]
    rw [mul_pow, pow_mul]
    ring
  have hsum : HasSum f (Real.cosh (parameter*z)) := by
    simpa only [hf] using Real.hasSum_cosh (parameter*z)
  have heq (n : ℕ) : f (n+3) = coefficient (6+2*n)*u^(3+n) := by
    dsimp only [f]
    rw [show 2*(n+3)=6+2*n by omega, add_comm n 3]
  have ha : Summable (fun n : ℕ => coefficient (6+2*n)*u^(3+n)) := by
    simpa only [heq] using (summable_nat_add_iff 3).mpr hsum.summable
  have htail := tail_geometric 6 3 (by decide) (sq_nonneg z) (squared_nonneg_le_one hz) ha
  have hcoef : coefficient 6 * (1-ratio)⁻¹ ≤ 1/9000 := by
    norm_num [coefficient, parameter, ratio, Nat.factorial]
  have hsum' := (hsum.summable.sum_add_tsum_nat_add 3).trans hsum.tsum_eq
  have hinit : (∑ n ∈ Finset.range 3, f n) =
      1 + parameter^2/2*u + parameter^4/24*u^2 := by
    norm_num [f, coefficient, Finset.sum_range_succ, Nat.factorial]
  rw [hinit] at hsum'
  simp only [heq] at hsum'
  rw [← hsum']
  change _ ≤ 1 + parameter^2/2*u + parameter^4/24*u^2 + u^3/9000
  have hfin := htail.trans (mul_le_mul_of_nonneg_left hcoef (by positivity))
  linarith only [hfin]

set_option maxHeartbeats 2500000 in
private theorem z_sinh_poly {z : ℝ} (hz : |z| ≤ 1) :
    z*Real.sinh (parameter*z) ≤ parameter*z^2 +
      parameter^3/6*(z^2)^2 + (z^2)^3/1000 := by
  let u := z^2
  let f (n : ℕ) := coefficient (2*n+1)*u^(n+1)
  have hf (n : ℕ) : z*((parameter*z)^(2*n+1) / ((2*n+1).factorial:ℝ)) = f n := by
    have hzpower : z^(2*n+1)*z = (z^2)^(n+1) := by
      rw [← pow_succ, ← pow_mul]
      congr 1
    dsimp only [f, coefficient, u]
    rw [mul_pow, ← hzpower]
    ring
  have hsum : HasSum f (z*Real.sinh (parameter*z)) := by
    have h := (Real.hasSum_sinh (parameter*z)).mul_left z
    change HasSum (fun n : ℕ => z*((parameter*z)^(2*n+1) / ((2*n+1).factorial:ℝ))) _ at h
    simpa only [hf] using h
  have heq (n : ℕ) : f (n+2) = coefficient (5+2*n)*u^(3+n) := by
    dsimp only [f]
    rw [show 2*(n+2)+1=5+2*n by omega, show n+2+1=3+n by omega]
  have ha : Summable (fun n : ℕ => coefficient (5+2*n)*u^(3+n)) := by
    simpa only [heq] using (summable_nat_add_iff 2).mpr hsum.summable
  have htail := tail_geometric 5 3 (by decide) (sq_nonneg z) (squared_nonneg_le_one hz) ha
  have hcoef : coefficient 5 * (1-ratio)⁻¹ ≤ 1/1000 := by
    norm_num [coefficient, parameter, ratio, Nat.factorial]
  have hsum' := (hsum.summable.sum_add_tsum_nat_add 2).trans hsum.tsum_eq
  have hinit : (∑ n ∈ Finset.range 2, f n) = parameter*u + parameter^3/6*u^2 := by
    norm_num [f, coefficient, Finset.sum_range_succ, Nat.factorial]
  rw [hinit] at hsum'
  simp only [heq] at hsum'
  rw [← hsum']
  change _ ≤ parameter*u + parameter^3/6*u^2 + u^3/1000
  have hfin := htail.trans (mul_le_mul_of_nonneg_left hcoef (by positivity))
  linarith only [hfin]

set_option maxHeartbeats 2500000 in
private theorem polynomial_comparison {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (1+c*(2*u-1))*(1+parameter^2/2*u+parameter^4/24*u^2+u^3/9000)
        +d*(parameter*u+parameter^3/6*u^2+u^3/1000)
      ≤ rate*(1-d+c+(2*d-8*c)*u+8*c*u^2) := by
  have hu1' : 0 ≤ 1-u := sub_nonneg.mpr hu1
  let bernstein : ℝ := (844141/12500000000:ℝ)*(1-u)^4
    + (12259663/100000000000:ℝ)*u*(1-u)^3
    + (484248977/1280000000000:ℝ)*u^2*(1-u)^2
    + (115948739/300000000000:ℝ)*u^3*(1-u)
    + (3622199683/57600000000000:ℝ)*u^4
  have hpos : 0 ≤ bernstein := by dsimp [bernstein]; positivity
  have hid :
      rate*(1-d+c+(2*d-8*c)*u+8*c*u^2)
      - ((1+c*(2*u-1))*(1+parameter^2/2*u+parameter^4/24*u^2+u^3/9000)
          +d*(parameter*u+parameter^3/6*u^2+u^3/1000)) = bernstein := by
    unfold bernstein rate d c parameter
    ring
  linarith only [hid, hpos]

set_option maxHeartbeats 2500000 in
private theorem hyperbolic_comparison {z : ℝ} (hz : |z|≤1) :
    (1+c*(2*z^2-1))*Real.cosh (parameter*z)+d*(z*Real.sinh (parameter*z))
      ≤ rate*(1-d+c+(2*d-8*c)*z^2+8*c*(z^2)^2) := by
  have hpos : 0 ≤ 1+c*(2*z^2-1) := by
    nlinarith only [sq_nonneg z, show c=(1603/1000000:ℝ) by rfl]
  exact (add_le_add (mul_le_mul_of_nonneg_left (cosh_poly hz) hpos)
    (mul_le_mul_of_nonneg_left (z_sinh_poly hz) (by norm_num [d]))).trans
      (polynomial_comparison (sq_nonneg z) (squared_nonneg_le_one hz))

set_option maxHeartbeats 2500000 in
private def balance (t : ℝ) : ℝ := 1+d*wave t+c*wave (2*t)

set_option maxHeartbeats 2500000 in
private theorem wave_double (t : ℝ) : wave (2*t) = 2*(wave t)^2-1 := by
  unfold wave
  rw [show 2*Real.pi*(2*t)=2*(2*Real.pi*t) by ring, Real.cos_two_mul]

set_option maxHeartbeats 2500000 in
private theorem wave_half_shift (t : ℝ) : wave (t+1/2) = -wave t := by
  unfold wave
  rw [show 2*Real.pi*(t+1/2)=2*Real.pi*t+Real.pi by ring,Real.cos_add_pi]

set_option maxHeartbeats 2500000 in
private theorem balance_bound (t : ℝ) : 3/4 ≤ balance t ∧ balance t ≤ 3/2 := by
  have h1 : -1 ≤ wave t := Real.neg_one_le_cos _
  have h2 : wave t ≤ 1 := Real.cos_le_one _
  have h3 : -1 ≤ wave (2*t) := Real.neg_one_le_cos _
  have h4 : wave (2*t) ≤ 1 := Real.cos_le_one _
  dsimp [balance, d, c]
  constructor <;> linarith only [h1, h2, h3, h4]

set_option maxHeartbeats 2500000 in
private theorem transfer (g : ℝ → ℝ) (hg : Continuous g) (hp : Function.Periodic g 1)
    (hn : ∀ t, 0 ≤ g t) :
    (∫ t in (0:ℝ)..1, exp (parameter*wave t)*balance t*g (2*t)) ≤
      rate*(∫ t in (0:ℝ)..1, balance t*g t) := by
  let f := fun t : ℝ => exp (parameter*wave t)*balance t*g (2*t)
  have hf : Continuous f := by dsimp [f, balance, wave]; fun_prop
  have hs : Continuous (fun t : ℝ => f (t+1/2)) := hf.comp (continuous_id.add continuous_const)
  have hb : Continuous balance := by unfold balance wave; fun_prop
  have hr : Continuous (fun t : ℝ => 2*rate*(balance (2*t)*g (2*t))) := by fun_prop
  change (∫ t in (0:ℝ)..1, f t) ≤ _
  rw [pairHalves f hf]
  calc
    _ ≤ ∫ t in (0:ℝ)..(1/2), 2*rate*(balance (2*t)*g (2*t)) := by
      apply intervalIntegral.integral_mono_on (by norm_num) ((hf.add hs).intervalIntegrable ..)
        (hr.intervalIntegrable ..)
      intro t _
      have hkernel : exp (parameter*wave t)*balance t +
          exp (parameter*wave (t+1/2))*balance (t+1/2)
          ≤ 2*(rate*balance (2*t)) := by
        have hw : |wave t| ≤ 1 := Real.abs_cos_le_one _
        have hbal : balance (2*t) = 1-d+c+(2*d-8*c)*(wave t)^2+8*c*((wave t)^2)^2 := by
          unfold balance
          rw [wave_double (2*t), wave_double t]
          ring
        have hleft : exp (parameter*wave t)*balance t +
            exp (parameter*wave (t+1/2))*balance (t+1/2) =
              2*((1+c*(2*(wave t)^2-1))*Real.cosh (parameter*wave t)
                +d*(wave t*Real.sinh (parameter*wave t))) := by
          unfold balance
          rw [wave_double t, wave_half_shift t, wave_double (t+1/2), wave_half_shift t]
          rw [Real.cosh_eq, Real.sinh_eq, mul_neg]
          ring
        rw [hleft, hbal]
        exact mul_le_mul_of_nonneg_left (hyperbolic_comparison hw) (by norm_num)
      change exp (parameter*wave t)*balance t*g (2*t) +
          exp (parameter*wave (t+1/2))*balance (t+1/2)*g (2*(t+1/2)) ≤ _
      rw [show 2*(t+1/2)=2*t+1 by ring, hp (2*t), ←add_mul]
      exact (mul_le_mul_of_nonneg_right hkernel (hn _)).trans_eq (by ring)
    _ = _ := by rw [intervalIntegral.integral_const_mul, scaleHalf (fun t => balance t*g t)]; ring

set_option maxHeartbeats 2500000 in
private theorem moment (m : ℕ) :
    (∫ t in (0:ℝ)..1, exp (parameter*packet m t)) ≤ 2*rate^m := by
  have hc (k : ℕ) : Continuous (fun t => exp (parameter*series k t)) := by unfold series; fun_prop
  have hb : Continuous balance := by unfold balance wave; fun_prop
  have hp (k : ℕ) : Function.Periodic (fun t => exp (parameter*series k t)) 1 :=
    fun t => congrArg (fun u : ℝ => exp (parameter*u)) (periodSeries k t)
  have h (k : ℕ) :
      (∫ t in (0:ℝ)..1, balance t * exp (parameter*series k t)) ≤ rate^k*(3/2:ℝ) := by
    induction k with
    | zero =>
      simp only [series,Finset.range_zero,Finset.sum_empty,mul_zero,Real.exp_zero,mul_one,pow_zero,one_mul]
      calc
        _ ≤ ∫ _t in (0:ℝ)..1, (3/2:ℝ) := intervalIntegral.integral_mono_on (by norm_num)
          (hb.intervalIntegrable ..) intervalIntegrable_const (fun t _ => (balance_bound t).2)
        _ = _ := by simp
    | succ k ih =>
      simp only [seriesSucc,mul_add,Real.exp_add]
      have z := transfer _ (hc k) (hp k) (fun t => (Real.exp_pos _).le)
      change (∫ t in (0:ℝ)..1, exp (parameter*Real.cos (2*Real.pi*t))*balance t*
        exp (parameter*series k (2*t))) ≤ _ at z
      simp_rw [show ∀ x y z : ℝ, x*(y*z)=y*x*z by intros; ring]
      exact z.trans ((mul_le_mul_of_nonneg_left ih (by norm_num [rate])).trans_eq (by rw [pow_succ]; ring))
  have sh (t : ℝ) : packet m t = series m (2*t) := by
    unfold packet series
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    rw [pow_succ]
    ring
  simp only [sh]
  rw [doublePeriod _ (hc m) (hp m)]
  have hl (t : ℝ) : 1 ≤ (4/3:ℝ)*balance t := by
    linarith only [(balance_bound t).1]
  calc
    _ ≤ ∫ t in (0:ℝ)..1, (4/3:ℝ)*(balance t*exp (parameter*series m t)) := by
      apply intervalIntegral.integral_mono_on (by norm_num) ((hc m).intervalIntegrable ..)
        ((continuous_const.mul (hb.mul (hc m))).intervalIntegrable ..)
      intro t _
      change exp (parameter*series m t) ≤ (4/3:ℝ)*(balance t*exp (parameter*series m t))
      simpa only [one_mul,mul_assoc] using mul_le_mul_of_nonneg_right (hl t) (Real.exp_pos _).le
    _ ≤ (4/3:ℝ)*(rate^m*(3/2:ℝ)) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (h m) (by norm_num)
    _ = _ := by ring

set_option maxHeartbeats 2500000 in
private theorem rate_with_tilt : exp (-parameter/2)*rate ≤ (33403/40000:ℝ) := by
  have hex : (rate / (33403/40000:ℝ)) ≤ exp (parameter/2) := by
    apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num [parameter] : 0 ≤ parameter/2) 6)
    norm_num [Finset.sum_range_succ, Nat.factorial, parameter, rate]
  rw [show -parameter/2 = -(parameter/2) by ring, Real.exp_neg, ← div_eq_inv_mul]
  exact (div_le_iff₀ (Real.exp_pos _)).2
    (by simpa only [mul_comm] using (div_le_iff₀ (by norm_num : (0:ℝ)<33403/40000)).mp hex)

set_option maxHeartbeats 2500000 in
private theorem tail (m : ℕ) :
    (∫ t in (0:ℝ)..1, if (m:ℝ)/2 < packet m t then (1:ℝ) else 0) ≤ 2*(33403/40000:ℝ)^m := by
  let A := {t : ℝ | (m:ℝ)/2 < packet m t}
  have hc : Continuous (packet m) := by unfold packet; fun_prop
  have hA : MeasurableSet A := (isOpen_lt (continuous_const : Continuous (fun _ : ℝ => (m:ℝ)/2)) hc).measurableSet
  have hi : IntervalIntegrable (A.indicator (fun _ => (1:ℝ))) MeasureTheory.volume (0:ℝ) 1 :=
    ⟨intervalIntegrable_const.1.indicator hA,intervalIntegrable_const.2.indicator hA⟩
  have hp : 0 < parameter := by norm_num [parameter]
  have he : Continuous (fun t => exp (-parameter*(m:ℝ)/2) * exp (parameter*packet m t)) := by fun_prop
  change (∫ t in (0:ℝ)..1, A.indicator (fun _ => (1:ℝ)) t) ≤ _
  calc
    _ ≤ ∫ t in (0:ℝ)..1, exp (-parameter*(m:ℝ)/2) * exp (parameter*packet m t) := by
      apply intervalIntegral.integral_mono_on (by norm_num) hi (he.intervalIntegrable ..)
      intro t _
      by_cases h : t ∈ A
      · rw [Set.indicator_of_mem h,←Real.exp_add]
        apply Real.one_le_exp_iff.mpr
        change (m:ℝ)/2 < packet m t at h
        nlinarith only [mul_pos hp (sub_pos.mpr h)]
      · rw [Set.indicator_of_notMem h]
        positivity
    _ ≤ exp (-parameter*(m:ℝ)/2) * (2*rate^m) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (moment m) (Real.exp_pos _).le
    _ = 2*(exp (-parameter/2)*rate)^m := by
      rw [mul_pow, ← Real.exp_nat_mul, show (m:ℝ)*(-parameter/2) = -parameter*(m:ℝ)/2 by ring]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold rate; positivity) rate_with_tilt m) (by norm_num)

set_option maxHeartbeats 2500000 in
theorem half_tail (m : ℕ) :
    (∫ t in (0:ℝ)..1,
      if (m:ℝ)/2 < ∑ j ∈ Finset.range m, Real.cos (2*Real.pi*(2:ℝ)^(j+1)*t)
      then (1:ℝ) else 0) ≤ 2*(33403/40000:ℝ)^m :=
  tail m


set_option maxHeartbeats 2500000 in
private def length (n : ℕ) : ℕ := max 1 (Nat.log 2 n / 2)
set_option maxHeartbeats 2500000 in
private def decay : ℝ := 99999/100000

set_option maxHeartbeats 2500000 in
private theorem scaled_decay (m j : ℕ) (hj : 1000*j ≤ 260*m) :
    (2:ℝ)^j * (33403/40000:ℝ)^m ≤ decay^m := by
  apply le_of_pow_le_pow_left₀ (n := 50) (by decide) (by unfold decay; positivity)
  have hcert : (2:ℝ)^13 * (33403/40000:ℝ)^50 ≤ decay^50 := by norm_num [decay]
  have hj' : j*50 ≤ 13*m := by omega
  calc
    _ = (2:ℝ)^(j*50) * (33403/40000:ℝ)^(m*50) := by rw [mul_pow, ←pow_mul, ←pow_mul]
    _ ≤ (2:ℝ)^(13*m) * (33403/40000:ℝ)^(m*50) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hj'
    _ = ((2:ℝ)^13 * (33403/40000:ℝ)^50)^m := by
      rw [mul_pow, ←pow_mul, ←pow_mul, Nat.mul_comm 50 m]
    _ ≤ (decay^50)^m := pow_le_pow_left₀ (by positivity) hcert _
    _ = _ := by rw [←pow_mul, ←pow_mul, Nat.mul_comm]

set_option maxHeartbeats 2500000 in
private theorem window_integ {D : Set ℝ} (hD : MeasurableSet D) :
    IntervalIntegrable (D.indicator (fun _ => (1:ℝ))) MeasureTheory.volume (0:ℝ) 1 :=
  ⟨intervalIntegrable_const.1.indicator hD, intervalIntegrable_const.2.indicator hD⟩

set_option maxHeartbeats 2500000 in
theorem strip_for_subset :
    ∃ N : ℕ, ∀ n ≥ N, ∀ j : ℕ, 1000*j ≤ 260*length n →
      ∀ D : Set ℝ, MeasurableSet D →
      (∀ t ∈ D, (length n:ℝ)/2 < packet (length n) t) →
      ((2:ℝ)^j*((n:ℝ)*(1+Real.log (n:ℝ))^4)) *
        (∫ t in (0:ℝ)..1, D.indicator (fun _ => (1:ℝ)) t) ≤
          (n:ℝ)/(100000*(1+Real.log (n:ℝ))^2) := by
  let a := -Real.log decay
  have hd0 : 0 < decay := by norm_num [decay]
  have hd1 : decay < 1 := by norm_num [decay]
  have ha : 0 < a := neg_pos.mpr (Real.log_neg hd0 hd1)
  have ht : Filter.Tendsto (fun x : ℝ => x^(6:ℕ)*Real.exp (-a*x))
      Filter.atTop (nhds 0) := by
    simpa only [Real.rpow_natCast] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((6:ℕ):ℝ) a ha
  have he : (0:ℝ) < 1/(2*100000*5^6) := by norm_num
  obtain ⟨R,hR⟩ := Filter.eventually_atTop.mp (ht.eventually_lt_const he)
  obtain ⟨M,hM⟩ := exists_nat_ge R
  refine ⟨max 1 (2^(2*M)), ?_⟩
  intro n hn j hj D hD hsub
  have hn1 : 1 ≤ n := by omega
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2^(2*M) ≤ n by omega)
  have hl1 : 1 ≤ length n := le_max_left _ _
  have hlM : M ≤ length n := by unfold length; omega
  have htM := hR (length n:ℝ) (hM.trans (by exact_mod_cast hlM))
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hx : (n:ℝ) < (2:ℝ)^((Nat.log 2 n)+1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1<2) n
  have hln := Real.log_le_log hn0 hx.le
  rw [Real.log_pow] at hln
  have hceil : Nat.log 2 n + 1 ≤ 2*length n+2 := by unfold length; omega
  have hrceil : ((Nat.log 2 n + 1:ℕ):ℝ) ≤ 2*(length n:ℝ)+2 := by exact_mod_cast hceil
  have ht2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  let logFactor : ℝ := 1+Real.log (n:ℝ)
  have hpoly : logFactor ≤ 5*(length n:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left ht2 (Nat.cast_nonneg (α := ℝ) (Nat.log 2 n + 1))
    have hl : (1:ℝ) ≤ length n := by exact_mod_cast hl1
    dsimp [logFactor]
    linarith
  have hfactorPos : 0 < logFactor := by
    have hz := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn1)
    dsimp [logFactor]
    linarith
  have hdecayEq : decay^(length n) = Real.exp (-a*(length n:ℝ)) := by
    rw [show -a*(length n:ℝ) = (length n:ℝ)*Real.log decay by dsimp [a]; ring,
      Real.exp_nat_mul, Real.exp_log hd0]
  have hlittle : 2*logFactor^6*decay^(length n) ≤ 1/100000 := by
    calc
      _ ≤ 2*(5*(length n:ℝ))^6*decay^(length n) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hfactorPos.le hpoly 6) (by norm_num))
          (pow_nonneg hd0.le _)
      _ ≤ _ := by
        rw [mul_pow, hdecayEq]
        norm_num at htM ⊢
        linarith only [htM]
  let A := {t : ℝ | (length n:ℝ)/2 < packet (length n) t}
  have hc : Continuous (packet (length n)) := by unfold packet; fun_prop
  have hA : MeasurableSet A :=
    (isOpen_lt (continuous_const : Continuous (fun _ : ℝ => (length n:ℝ)/2)) hc).measurableSet
  have harea : (∫ t in (0:ℝ)..1, D.indicator (fun _ => (1:ℝ)) t) ≤
      2*(33403/40000:ℝ)^(length n) := by
    apply le_trans _ (tail (length n))
    change _ ≤ ∫ t in (0:ℝ)..1, A.indicator (fun _ => (1:ℝ)) t
    apply intervalIntegral.integral_mono_on (by norm_num) (window_integ hD) (window_integ hA)
    intro t _
    by_cases h : t ∈ D
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show t ∈ A from hsub t h)]
    · rw [Set.indicator_of_notMem h]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  let I : ℝ := ∫ t in (0:ℝ)..1, D.indicator (fun _ => (1:ℝ)) t
  change ((2:ℝ)^j*((n:ℝ)*logFactor^4))*I ≤
    (n:ℝ)/(100000*logFactor^2)
  have hscaled : (2:ℝ)^j*I ≤ 2*decay^(length n) := by
    calc
      _ ≤ (2:ℝ)^j*(2*(33403/40000:ℝ)^(length n)) :=
        mul_le_mul_of_nonneg_left harea (by positivity)
      _ = 2*((2:ℝ)^j*(33403/40000:ℝ)^(length n)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (scaled_decay (length n) j hj) (by norm_num)
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = (n:ℝ)*(100000*logFactor^6*((2:ℝ)^j*I)) := by ring
    _ ≤ (n:ℝ)*(100000*logFactor^6*(2*decay^(length n))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hscaled (by positivity)) (by positivity)
    _ = (n:ℝ)*(100000*(2*logFactor^6*decay^(length n))) := by ring
    _ ≤ _ := by
      have hfin := mul_le_mul_of_nonneg_left hlittle (by norm_num : 0 ≤ (100000:ℝ))
      norm_num at hfin
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hfin (by positivity : 0 ≤ (n:ℝ))

set_option maxHeartbeats 2500000 in
private def arcs (n Q : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧
    |t - (a:ℝ)/q| ≤ (Q:ℝ)/((q:ℝ)*n)}

set_option maxHeartbeats 2500000 in
private theorem arcs_measurable (n Q : ℕ) : MeasurableSet (arcs n Q) := by
  let Index := {i : ℕ × ℕ // 1 ≤ i.1 ∧ i.1 ≤ Q ∧ i.2 ≤ i.1 ∧ i.2.Coprime i.1}
  have eq : arcs n Q = ⋃ i : Index,
      {t : ℝ | |t-(i.val.2:ℝ)/(i.val.1:ℝ)| ≤ (Q:ℝ)/((i.val.1:ℝ)*(n:ℝ))} := by
    ext t
    constructor
    · rintro ⟨q,a,hq,hQ,ha,hc,ht⟩
      exact Set.mem_iUnion.mpr ⟨⟨(q,a),hq,hQ,ha,hc⟩,ht⟩
    · intro ht
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ht
      exact ⟨i.val.1,i.val.2,i.property.1,i.property.2.1,i.property.2.2.1,
        i.property.2.2.2,hi⟩
  rw [eq]
  exact MeasurableSet.iUnion fun _ =>
    (isClosed_le (continuous_abs.comp (continuous_id.sub continuous_const))
      continuous_const).measurableSet

set_option maxHeartbeats 2500000 in
private def primeLog (k : ℕ) : ℝ := if k.Prime then Real.log (k:ℝ) else 0
set_option maxHeartbeats 2500000 in
private def bulk (n k : ℕ) : ℝ := primeLog k - if k^3≤n then primeLog k else 0
set_option maxHeartbeats 2500000 in
private def energy (n : ℕ) (t : ℝ) : ℝ :=
  ‖∑ k ∈ Finset.range (n+1), (bulk n k:ℂ) *
    Complex.exp (((2*Real.pi*((k:ℝ)*t):ℝ):ℂ)*Complex.I)‖^2
set_option maxHeartbeats 2500000 in
private def grid (n : ℕ) := (Nat.log 2 (n+2))^2
set_option maxHeartbeats 2500000 in
private def height (n j : ℕ) : ℝ := (2:ℝ)^j*((n:ℝ)*(1+Real.log (n:ℝ))^4)
set_option maxHeartbeats 2500000 in
private def bin (n j : ℕ) : Set ℝ := {t : ℝ |
  t ∉ arcs n (grid n) ∧ (1:ℝ)/2 < packet (length n) t/(length n:ℝ) ∧
  t ∉ arcs n ((grid n)^2) ∧ height n j < energy n t ∧ energy n t ≤ 2*height n j}

/- The initial-strip estimate for the exact high-prime sum of L-goldbach-cut-073c33896df9cbcd8c0d2ec1. -/
set_option maxHeartbeats 2500000 in
theorem actual_prime_strip :
    ∃ N : ℕ, ∀ n ≥ N, ∀ j : ℕ, 1000*j ≤ 260*length n →
      height n j * (∫ t in (0:ℝ)..1, (bin n j).indicator (fun _ => (1:ℝ)) t) ≤
        (n:ℝ)/(100000*(1+Real.log (n:ℝ))^2) := by
  obtain ⟨N,hN⟩ := strip_for_subset
  refine ⟨N,fun n hn j hj => ?_⟩
  have hp : Continuous (fun t => packet (length n) t/(length n:ℝ)) := by unfold packet; fun_prop
  have hE : Continuous (energy n) := by unfold energy; fun_prop
  have hbin : MeasurableSet (bin n j) := by
    change MeasurableSet ((arcs n (grid n))ᶜ ∩
      ({t : ℝ | (1:ℝ)/2 < packet (length n) t/(length n:ℝ)} ∩
      ((arcs n ((grid n)^2))ᶜ ∩ ({t : ℝ | height n j < energy n t} ∩
      {t : ℝ | energy n t ≤ 2*height n j}))))
    exact (arcs_measurable _ _).compl.inter
      ((isOpen_lt continuous_const hp).measurableSet.inter
        ((arcs_measurable _ _).compl.inter ((isOpen_lt continuous_const hE).measurableSet.inter
          (isClosed_le hE continuous_const).measurableSet)))
  apply hN n hn j hj (bin n j) hbin
  intro t ht
  have hL : 0 < (length n:ℝ) := by
    unfold length
    exact_mod_cast (show 0 < max 1 (Nat.log 2 n/2) by omega)
  have h := (lt_div_iff₀ hL).mp ht.2.1
  linarith only [h]

end
end PacketMediumLowerPressure

open scoped BigOperators

set_option maxHeartbeats 2500000 in
theorem PacketMediumLowerPressure.improved_frozen_initial_strip :
    ∃ (x1 : ℕ),   ∀ x2 ≥ x1,     have x4 : ℕ := Max.max (1 : ℕ) (Nat.log (2 : ℕ) x2 / (2 : ℕ));     have x5 : ℕ := Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ);     have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x6 ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - ↑x9 / ↑x8| ≤ ↑x6 / (↑x8 * ↑x2)};     have x7 : ℕ → ℝ := fun (x7 : ℕ) => if Nat.Prime x7 then Real.log ↑x7 else (0 : ℝ);     have x8 : ℝ → ℝ := fun (x8 : ℝ) => ‖∑ x9 ∈ Finset.range (x2 + (1 : ℕ)), ↑(x7 x9 - if x9 ^ (3 : ℕ) ≤ x2 then x7 x9 else (0 : ℝ)) * Complex.exp (↑((2 : ℝ) * Real.pi * (↑x9 * x8)) * Complex.I)‖ ^ (2 : ℕ);     have x9 : ℝ := (1 : ℝ) + Real.log ↑x2;     ∀ (x10 : ℕ),       (1000 : ℕ) * x10 ≤ (260 : ℕ) * x4 →         have x12 : ℝ := (2 : ℝ) ^ x10 * (↑x2 * x9 ^ (4 : ℕ));         x12 * ∫ (x13 : ℝ) in (0 : ℝ)..(1 : ℝ), {x14 : ℝ | x14 ∉ x6 x5 ∧ (1 / 2 : ℝ) < (∑ x15 ∈ Finset.range x4, Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x15 + (1 : ℕ)) * x14)) / ↑x4 ∧ x14 ∉ x6 (x5 ^ (2 : ℕ)) ∧ x12 < x8 x14 ∧ x8 x14 ≤ (2 : ℝ) * x12}.indicator (fun (x14 : ℝ) => (1 : ℝ)) x13 ≤ ↑x2 / ((100000 : ℝ) * x9 ^ (2 : ℕ)) :=
  PacketMediumLowerPressure.actual_prime_strip


/- Append the body after PacketMediumLowerPressure so its private moments
and the period-doubling identities are in scope. -/

namespace PacketMediumLowerPressure

noncomputable section

open MeasureTheory Real Finset

set_option maxHeartbeats 2500000 in
private theorem continuous_series_grid (m : ℕ) : Continuous (series m) := by
  unfold series
  fun_prop

set_option maxHeartbeats 2500000 in
private theorem gaussian_grid_pair_bound (σ t : ℝ) :
    Real.exp (σ * wave t) + Real.exp (σ * wave (t+1/2)) ≤ 2 * Real.exp (σ^2/2) := by
  rw [wave_half_shift, mul_neg]
  have hw : (wave t)^2 ≤ 1 := squared_nonneg_le_one (Real.abs_cos_le_one _)
  have hsq : (σ * wave t)^2 / 2 ≤ σ^2/2 := by
    nlinarith only [mul_nonneg (sq_nonneg σ) (sub_nonneg.mpr hw)]
  calc
    _ = 2 * Real.cosh (σ*wave t) := by rw [Real.cosh_eq]; ring
    _ ≤ 2 * Real.exp (σ^2/2) := mul_le_mul_of_nonneg_left
      ((Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.mpr hsq)) (by norm_num)

set_option maxHeartbeats 2500000 in
private theorem gaussian_grid_transfer (σ : ℝ) (m : ℕ) :
    (∫ t in (0 : ℝ)..1, Real.exp (σ * series (m+1) t)) ≤
      Real.exp (σ^2/2) * (∫ t in (0 : ℝ)..1, Real.exp (σ * series m t)) := by
  let f (t : ℝ) := Real.exp (σ * series (m+1) t)
  let g (t : ℝ) := Real.exp (σ * series m t)
  have hf : Continuous f := Real.continuous_exp.comp (continuous_const.mul (continuous_series_grid (m+1)))
  have hg : Continuous g := Real.continuous_exp.comp (continuous_const.mul (continuous_series_grid m))
  have hp : Function.Periodic g 1 :=
    fun t => congrArg (fun v : ℝ => Real.exp (σ * v)) (periodSeries m t)
  have hpoint (t : ℝ) : f t = Real.exp (σ * wave t) * g (2*t) := by
    change Real.exp (σ * series (m+1) t) =
      Real.exp (σ * Real.cos (2*Real.pi*t)) * Real.exp (σ * series m (2*t))
    rw [seriesSucc, mul_add, Real.exp_add]
  have hpairBound (t : ℝ) : f t + f (t+1/2) ≤ 2 * Real.exp (σ^2/2) * g (2*t) := by
    rw [hpoint t, hpoint (t+1/2), show 2*(t+1/2) = 2*t+1 by ring, hp (2*t), ← add_mul]
    have hgpos : 0 ≤ g (2*t) := (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_right (gaussian_grid_pair_bound σ t) hgpos
  have hpair : Continuous (fun t => f t + f (t+1/2)) :=
    hf.add (hf.comp (continuous_id.add continuous_const))
  have hmajor : Continuous (fun t => 2 * Real.exp (σ^2/2) * g (2*t)) :=
    continuous_const.mul (hg.comp (continuous_const.mul continuous_id))
  change (∫ t in (0 : ℝ)..1, f t) ≤ Real.exp (σ^2/2) * (∫ t in (0 : ℝ)..1, g t)
  calc
    _ = ∫ t in (0 : ℝ)..(1/2), f t + f (t+1/2) := pairHalves f hf
    _ ≤ ∫ t in (0 : ℝ)..(1/2), 2 * Real.exp (σ^2/2) * g (2*t) :=
      intervalIntegral.integral_mono_on (by norm_num) (hpair.intervalIntegrable ..)
        (hmajor.intervalIntegrable ..) (fun t _ => hpairBound t)
    _ = _ := by rw [intervalIntegral.integral_const_mul, scaleHalf g]; ring

set_option maxHeartbeats 2500000 in
private theorem gaussian_grid_moment (σ : ℝ) (m : ℕ) :
    (∫ t in (0:ℝ)..1, Real.exp (σ * PacketExteriorGrid.dyadicCosineSum m t)) ≤
      Real.exp ((m : ℝ) * (σ^2/2)) := by
  have hSeries (k : ℕ) :
      (∫ t in (0:ℝ)..1, Real.exp (σ * series k t)) ≤ (Real.exp (σ^2/2))^k := by
    induction k with
    | zero => simp [series]
    | succ k ih =>
      exact (gaussian_grid_transfer σ k).trans
        ((mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans_eq (by rw [pow_succ' (Real.exp (σ^2/2)) k]))
  have hshift (t : ℝ) : PacketExteriorGrid.dyadicCosineSum m t = series m (2*t) := by
    unfold PacketExteriorGrid.dyadicCosineSum series
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    rw [pow_succ]
    ring
  simp only [hshift]
  have hcont : Continuous (fun t => Real.exp (σ * series m t)) := by unfold series; fun_prop
  have hp : Function.Periodic (fun t => Real.exp (σ * series m t)) 1 :=
    fun t => congrArg (fun v : ℝ => Real.exp (σ * v)) (periodSeries m t)
  rw [doublePeriod _ hcont hp, Real.exp_nat_mul]
  exact hSeries m

set_option maxHeartbeats 2500000 in
theorem resonantGrid_early_tail (m : ℕ) :
    volume.real (PacketExteriorGrid.packetTailRegion m ((m : ℝ)/32)) ≤
      Real.exp (-(m : ℝ)/2048) := by
  have h := PacketExteriorGrid.volumeReal_packetTailRegion_le_of_moment
    m ((m : ℝ)/32) (by norm_num : (0 : ℝ) ≤ 1/32) (gaussian_grid_moment (1/32) m)
  refine h.trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

set_option maxHeartbeats 2500000 in
private theorem grid_rate_exponential_bound (m : ℕ) :
    (33403/40000 : ℝ)^m ≤ Real.exp (-(13/50 : ℝ) * (m : ℝ) * Real.log 2) := by
  let r : ℝ := 33403/40000
  have hr : 0 < r := by norm_num [r]
  have hcert : (2:ℝ)^13 * r^50 ≤ 1 := by norm_num [r]
  have hl := Real.log_le_log (show 0 < (2:ℝ)^13 * r^50 by positivity) hcert
  have h2 : (2 : ℝ)^13 ≠ 0 := by norm_num
  rw [Real.log_mul h2 (pow_ne_zero 50 hr.ne'),
    Real.log_pow, Real.log_pow, Real.log_one] at hl
  norm_num only [Nat.cast_ofNat] at hl
  have hrLog : Real.log r ≤ -(13/50 : ℝ) * Real.log 2 := by linarith only [hl]
  have hm := mul_le_mul_of_nonneg_left hrLog (Nat.cast_nonneg m)
  calc
    r^m = Real.exp ((m : ℝ) * Real.log r) := by rw [Real.exp_nat_mul, Real.exp_log hr]
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [hm])

set_option maxHeartbeats 2500000 in
theorem resonantGrid_late_tail (m : ℕ) :
    volume.real (PacketExteriorGrid.packetTailRegion m ((m : ℝ)/2 - 4 * Real.pi)) ≤
      (2 * Real.exp (4 * Real.pi * (13/20 : ℝ))) *
        Real.exp (-(13/50 : ℝ) * (m : ℝ) * Real.log 2) := by
  have hσ : 0 ≤ parameter := by norm_num [parameter]
  have hM : (∫ t in (0 : ℝ)..1, Real.exp (parameter * PacketExteriorGrid.dyadicCosineSum m t))
      ≤ 2 * rate^m := moment m
  have h := PacketExteriorGrid.volumeReal_packetTailRegion_le_of_moment
    m ((m : ℝ)/2 - 4 * Real.pi) hσ hM
  calc
    _ ≤ Real.exp (-parameter*((m : ℝ)/2-4*Real.pi)) * (2*rate^m) := h
    _ = (2 * Real.exp (4 * Real.pi * parameter)) * (Real.exp (-parameter/2) * rate)^m := by
      rw [mul_pow, ← Real.exp_nat_mul,
        show -parameter*((m : ℝ)/2-4*Real.pi) =
          4*Real.pi*parameter + (m : ℝ)*(-parameter/2) by ring,
        Real.exp_add]
      ring
    _ ≤ _ := by
      unfold parameter
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (pow_le_pow_left₀ (by unfold rate; positivity) rate_with_tilt m).trans
        (grid_rate_exponential_bound m)

end

end PacketMediumLowerPressure


open Finset MeasureTheory Filter

namespace PacketExteriorProfileApplication

open PacketExteriorGrid PacketExteriorScalarProfile

noncomputable section

set_option maxHeartbeats 2500000 in
private def earlyFactor : ℝ := Real.exp (1/2048 : ℝ)

set_option maxHeartbeats 2500000 in
private def lateFactor (T : ℝ) : ℝ := T * Real.exp ((13/50 : ℝ) * Real.log 2)

set_option maxHeartbeats 2500000 in
private def logarithmFactor : ℝ := 1 + (Real.log 2)⁻¹

set_option maxHeartbeats 2500000 in
private theorem saving_le_earlyGridExponent : saving ≤ earlyGridExponent := by
  have hlog0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog1 : Real.log 2 ≤ 1 := by
    simpa only [show (2:ℝ)-1 = 1 by norm_num] using
      Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  unfold saving earlyGridExponent
  rw [le_div_iff₀ (mul_pos (by norm_num) hlog0)]
  linarith only [hlog1]

set_option maxHeartbeats 2500000 in
private theorem packetLength_cutoff_square_le {n : ℕ} (hn : 4 ≤ n) :
    ((2^packetLength n : ℕ) : ℝ)^2 ≤ (n : ℝ) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hp : 0 < ((2^packetLength n : ℕ) : ℝ)^2 := by positivity
  refine (Real.log_le_log_iff hp hn0).mp ?_
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.log_pow, Nat.cast_ofNat]
  nlinarith only [twice_packetLength_mul_logTwo_le_log hn]

set_option maxHeartbeats 2500000 in
private theorem floor_power_half_le {n : ℕ} (hn : 128 ≤ n) :
    (n : ℝ)^(2/7 : ℝ)/2 ≤ (⌊(n : ℝ)^(2/7 : ℝ)⌋₊ : ℝ) := by
  have hbase : (128:ℝ)^(2/7 : ℝ) = 4 := by
    have hpow : (2:ℝ)^(7:ℝ) = 128 := by
      calc
        _ = (2:ℝ)^(7:ℕ) := Real.rpow_natCast (2:ℝ) 7
        _ = 128 := by norm_num
    rw [← hpow, ← Real.rpow_mul (show (0:ℝ) ≤ 2 by norm_num),
      show (7:ℝ)*(2/7) = 2 by norm_num, Real.rpow_two]
    norm_num
  have hpower : 4 ≤ (n : ℝ)^(2/7 : ℝ) := by
    rw [← hbase]
    exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn) (by norm_num)
  linarith only [Nat.lt_floor_add_one ((n : ℝ)^(2/7 : ℝ)), hpower]

set_option maxHeartbeats 2500000 in
private theorem log_natCast_le {D n : ℕ} (hn : 1 ≤ n) (hD : D ≤ n) :
    Real.log (D : ℝ) ≤ Real.log (n : ℝ) := by
  by_cases h : D = 0
  · simpa [h] using Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)) (Nat.cast_le.mpr hD)

set_option maxHeartbeats 2500000 in
private theorem one_add_logTwo_le {n : ℕ} (hn : 1 ≤ n) :
    (Nat.log 2 n : ℝ) + 1 ≤ logarithmFactor * (1 + Real.log (n : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hpow : (2:ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_le_of_le_log (Nat.ne_of_gt hn) (le_rfl : Nat.log 2 n ≤ Nat.log 2 n)
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have hlog' := (le_div_iff₀ hlog2).mpr hlog
  rw [div_eq_mul_inv] at hlog'
  unfold logarithmFactor
  nlinarith only [hlog', hlogn, inv_nonneg.mpr hlog2.le]

set_option maxHeartbeats 2500000 in
private theorem selected_mem_range {q a : ℕ} {R : Set ℝ}
    (ha : a ∈ PacketMaskedBlock.selectedCenters q R) : a ≤ q := by
  classical
  exact Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp ha).1)

set_option maxHeartbeats 2500000 in
private theorem count_nonneg (R : Set ℝ) (q : ℕ) : 0 ≤ PacketPressureGlue.count R q := by
  unfold PacketPressureGlue.count
  positivity

set_option maxHeartbeats 2500000 in
private theorem count_le_two_mul {q : ℕ} (hq : 0 < q) (R : Set ℝ) :
    PacketPressureGlue.count R q ≤ 2*(q : ℝ) := by
  classical
  have hc : (PacketMaskedBlock.selectedCenters q R).card ≤ q+1 := calc
    _ ≤ (range (q+1)).card := card_le_card (fun a ha => (mem_filter.mp ha).1)
    _ = _ := card_range _
  unfold PacketPressureGlue.count
  have hc' : ((PacketMaskedBlock.selectedCenters q R).card : ℝ) ≤ (q : ℝ) + 1 := by
    exact_mod_cast hc
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  linarith only [hc', hq']

set_option maxHeartbeats 2500000 in
private theorem selected_witnesses {n q : ℕ} (hq : 0 < q) {R : Set ℝ}
    (hR : ∀ t ∈ R, (packetLength n : ℝ)/2 < dyadicCosineSum (packetLength n) t) :
    ResonantCenterWitnesses (packetLength n) q (PacketMaskedBlock.selectedCenters q R) := by
  classical
  intro a ha _ _
  obtain ⟨t, htR, htI⟩ := (mem_filter.mp ha).2
  have hq0 : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
  have heq : (1/2 : ℝ)/(q : ℝ) = 1/(2*(q : ℝ)) := by field_simp [hq0]
  change (a : ℝ)/q - (1/2 : ℝ)/q ≤ t ∧ t ≤ (a : ℝ)/q + (1/2 : ℝ)/q at htI
  rw [heq] at htI
  refine ⟨t, abs_le.mpr ⟨?_, ?_⟩, hR t htR⟩
  · linarith only [htI.1]
  · linarith only [htI.2]

set_option maxHeartbeats 2500000 in
private theorem count_le_mul_add_two {R : Set ℝ} {q : ℕ} (hq : 0 < q) (K : ℝ)
    (h : PacketPressureGlue.count R q/(q : ℝ) ≤ K + 2/(q : ℝ)) :
    PacketPressureGlue.count R q ≤ K*(q : ℝ) + 2 := by
  have hq0 : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hh := (div_le_iff₀ hq0).mp h
  rwa [add_mul, div_mul_cancel₀ _ hq0.ne'] at hh

set_option maxHeartbeats 2500000 in
private theorem distinct_weight_le {n d : ℕ} (hn : 1 ≤ n) (hd : 0 < d) (hdn : d ≤ n)
    (R : Set ℝ) :
    PacketPressureGlue.distinctWeight R d ≤
      (36*logarithmFactor*(1+Real.log (n : ℝ))^2)*PacketPressureGlue.count R d := by
  have hC := count_nonneg R d
  have hlog : 1 + Real.log (d : ℝ) ≤ 1 + Real.log (n : ℝ) := by
    exact add_le_add le_rfl (log_natCast_le hn hdn)
  have hNatLog : ((Nat.log 2 d+1 : ℕ) : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by
    exact_mod_cast Nat.succ_le_succ (Nat.log_mono_right hdn : Nat.log 2 d ≤ Nat.log 2 n)
  have hNatLog' := hNatLog.trans (one_add_logTwo_le hn)
  have hsum := (PacketGcdSummation.divisor_reciprocals hd).trans hlog
  have hl : 0 ≤ 1 + Real.log (n : ℝ) := by
    have h : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    positivity
  calc
    _ = 36*((Nat.log 2 d+1 : ℕ) : ℝ)*(∑ g ∈ d.divisors, (g : ℝ)⁻¹)*PacketPressureGlue.count R d := by
      unfold PacketPressureGlue.distinctWeight
      have h : (∑ g ∈ d.divisors, (((Nat.log 2 d+1 : ℕ) : ℝ)*(36/(g : ℝ)))) =
          ∑ g ∈ d.divisors, 36*((Nat.log 2 d+1 : ℕ) : ℝ)*(g : ℝ)⁻¹ := by
        exact sum_congr rfl (fun g _ => by ring)
      rw [h, ← mul_sum]
      ring
    _ ≤ (36*(logarithmFactor*(1+Real.log (n : ℝ))))*(1+Real.log (n : ℝ))*PacketPressureGlue.count R d := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ hsum ?_ ?_) hC
      · exact mul_le_mul_of_nonneg_left hNatLog' (by norm_num)
      · exact sum_nonneg fun g _ => by positivity
      · exact (mul_nonneg (by norm_num) ((Nat.cast_nonneg _).trans hNatLog'))
    _ = _ := by ring

/- The right-hand side of `PacketPressureGlue.energy_le_center_profile` satisfies a fixed
power saving for any set where the full dyadic packet exceeds half its length. -/
set_option maxHeartbeats 2500000 in
theorem center_profile_le {T : ℝ} (hT : 0 ≤ T)
    (hTailEarly : ∀ m : ℕ, volume.real (packetTailRegion m ((m : ℝ)/32)) ≤
      Real.exp (-(m : ℝ)/2048))
    (hTailLate : ∀ m : ℕ, volume.real (packetTailRegion m ((m : ℝ)/2 - 4*Real.pi)) ≤
      T*Real.exp (-(13/50 : ℝ)*(m : ℝ)*Real.log 2)) :
    ∃ K > 0, ∀ᶠ n : ℕ in atTop, ∀ (D P : ℕ) (R : Set ℝ) (W : ℝ),
      (D : ℝ) ≤ (n : ℝ)^(9/16 : ℝ) → P = ⌊(n : ℝ)^(2/7 : ℝ)⌋₊ →
      (∀ t ∈ R, (packetLength n : ℝ)/2 < dyadicCosineSum (packetLength n) t) →
      (2*W)^2 * (2 * ((Nat.log 2 n : ℝ)^2 *
        ((1+Real.log (D : ℝ))^2 * (∑ g ∈ Icc 1 D, PacketPressureGlue.alignedWeight n P R g) +
          ∑ d ∈ Icc 1 D, PacketPressureGlue.distinctWeight R d))) ≤
        K*W^2*(1+Real.log (n : ℝ))^5*(n : ℝ)^(1-saving) := by
  let A := earlyFactor
  let B := lateFactor T
  let M := 16 + 2*(A+B)
  let N := 36*logarithmFactor*(4+A+B)
  have hA : 0 ≤ A := by unfold A earlyFactor; positivity
  have hB : 0 ≤ B := by unfold B lateFactor; positivity
  have hlogFactor : 0 < logarithmFactor := by
    unfold logarithmFactor
    exact add_pos_of_pos_of_nonneg one_pos (inv_nonneg.mpr (Real.log_pos (by norm_num)).le)
  have hM : 0 < M := by unfold M; positivity
  have hN : 0 ≤ N := by unfold N; positivity
  refine ⟨8*logarithmFactor^2*(M+N), by positivity, ?_⟩
  filter_upwards [eventually_early_grid_threshold, eventually_ge_atTop (128 : ℕ)] with n hn hn128
  intro D P R W hD hP hR
  have hn1 : 1 ≤ n := by omega
  have hn0 : 0 < n := hn1
  have hx : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hDn : (D : ℝ) ≤ n := by
    refine hD.trans ?_
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx
      (show (9/16 : ℝ) ≤ 1 by norm_num)
  have hDn' : D ≤ n := Nat.cast_le.mp hDn
  have hP' : (n : ℝ)^(2/7 : ℝ)/2 ≤ (P : ℝ) := hP ▸ floor_power_half_le hn128
  let U := 2^packetLength n
  have hU : (U : ℝ)^2 ≤ (n : ℝ) := packetLength_cutoff_square_le hn.1
  have hSmall (q : ℕ) (hq : q ∈ Icc 1 D) : PacketPressureGlue.count R q ≤ 2*(q : ℝ) :=
    count_le_two_mul (mem_Icc.mp hq).1 R
  have hEarly (q : ℕ) (hq : q ∈ Icc 1 D) (hcap : (n : ℝ)^(15/56 : ℝ) ≤ (q : ℝ)) (hbelow : q < U) :
      PacketPressureGlue.count R q ≤ A*(n : ℝ)^(-saving)*(q : ℝ) + 2 := by
    have hq0 : 0 < q := (mem_Icc.mp hq).1
    refine count_le_mul_add_two hq0 _ ?_
    have hh := card_resonant_centers_div_le_early hn.1 hq0 hcap hbelow hn.2 hTailEarly
      (PacketMaskedBlock.selectedCenters q R) (fun _ ha => selected_mem_range ha) (selected_witnesses hq0 hR)
    refine hh.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ hA) le_rfl)
    exact Real.rpow_le_rpow_of_exponent_le hx (neg_le_neg saving_le_earlyGridExponent)
  have hLate (q : ℕ) (hq : q ∈ Icc 1 D) (habove : U ≤ q) :
      PacketPressureGlue.count R q ≤ B*(n : ℝ)^(-(13/100 : ℝ))*(q : ℝ) + 2 := by
    have hq0 : 0 < q := (mem_Icc.mp hq).1
    refine count_le_mul_add_two hq0 _ ?_
    have hh := card_resonant_centers_div_le_late hn0 hq0 habove hT hTailLate
      (PacketMaskedBlock.selectedCenters q R) (fun _ ha => selected_mem_range ha) (selected_witnesses hq0 hR)
    simpa only [PacketPressureGlue.count, B, lateFactor, mul_assoc] using hh
  let ℓ := 1 + Real.log (n : ℝ)
  let X := (n : ℝ)^(1-saving)
  have hℓ : 1 ≤ ℓ := by unfold ℓ; linarith only [Real.log_nonneg hx]
  have hℓ0 : 0 ≤ ℓ := zero_le_one.trans hℓ
  have hX : 0 ≤ X := by unfold X; positivity
  have hAligned : (∑ g ∈ Icc 1 D, PacketPressureGlue.alignedWeight n P R g) ≤ M*ℓ*X :=
    sum_aligned_le hx hA hB hDn hP' (PacketPressureGlue.count R) hSmall hEarly hLate
  have hDistinct : (∑ d ∈ Icc 1 D, PacketPressureGlue.distinctWeight R d) ≤ N*ℓ^2*X := by
    calc
      _ ≤ ∑ d ∈ Icc 1 D, (36*logarithmFactor*ℓ^2)*PacketPressureGlue.count R d :=
        sum_le_sum (fun d hd => distinct_weight_le hn1 (mem_Icc.mp hd).1 ((mem_Icc.mp hd).2.trans hDn') R)
      _ = (36*logarithmFactor*ℓ^2)*(∑ d ∈ Icc 1 D, PacketPressureGlue.count R d) := by rw [mul_sum]
      _ ≤ (36*logarithmFactor*ℓ^2)*((4+A+B)*X) := mul_le_mul_of_nonneg_left
        (sum_count_le hx hA hB hD hU (PacketPressureGlue.count R) hSmall hEarly hLate) (by positivity)
      _ = _ := by unfold N; ring
  have hlogD : 1+Real.log (D : ℝ) ≤ ℓ := add_le_add le_rfl (log_natCast_le hn1 hDn')
  have hlogD0 : 0 ≤ 1+Real.log (D : ℝ) := by
    by_cases h : D = 0
    · simp [h]
    · have hlog : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero h)
      positivity
  have hAligned0 : 0 ≤ ∑ g ∈ Icc 1 D, PacketPressureGlue.alignedWeight n P R g :=
    sum_nonneg fun g _ => PacketPressureGlue.alignedWeight_nonneg n P R g
  have hDistinct0 : 0 ≤ ∑ d ∈ Icc 1 D, PacketPressureGlue.distinctWeight R d :=
    sum_nonneg fun d _ => PacketPressureGlue.distinctWeight_nonneg R d
  have hInside0 : 0 ≤ (1+Real.log (D : ℝ))^2 *
        (∑ g ∈ Icc 1 D, PacketPressureGlue.alignedWeight n P R g) +
        ∑ d ∈ Icc 1 D, PacketPressureGlue.distinctWeight R d := by
    exact add_nonneg (mul_nonneg (sq_nonneg _) hAligned0) hDistinct0
  have hℓpow : ℓ^2 ≤ ℓ^3 := calc
    _ = ℓ^2*1 := by rw [mul_one]
    _ ≤ ℓ^2*ℓ := mul_le_mul_of_nonneg_left hℓ (sq_nonneg _)
    _ = _ := by ring
  have hInside : (1+Real.log (D : ℝ))^2 *
        (∑ g ∈ Icc 1 D, PacketPressureGlue.alignedWeight n P R g) +
        (∑ d ∈ Icc 1 D, PacketPressureGlue.distinctWeight R d) ≤ (M+N)*ℓ^3*X := calc
    _ ≤ ℓ^2*(M*ℓ*X) + N*ℓ^2*X := add_le_add
      (mul_le_mul (pow_le_pow_left₀ hlogD0 hlogD 2) hAligned hAligned0 (sq_nonneg _)) hDistinct
    _ ≤ ℓ^2*(M*ℓ*X) + N*ℓ^3*X := add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hℓpow hN) hX)
    _ = _ := by ring
  have hJ : (Nat.log 2 n : ℝ) ≤ logarithmFactor*ℓ := by
    have h := one_add_logTwo_le hn1
    change _ ≤ logarithmFactor*ℓ at h
    linarith only [h]
  calc
    _ ≤ (2*W)^2 * (2 * ((logarithmFactor*ℓ)^2 * ((M+N)*ℓ^3*X))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul (pow_le_pow_left₀ (by positivity) hJ 2) hInside hInside0 (sq_nonneg _))
        (by norm_num)) (sq_nonneg _)
    _ = _ := by change _ = (8*logarithmFactor^2*(M+N))*W^2*ℓ^5*X; ring

end

end PacketExteriorProfileApplication


open Filter Finset MeasureTheory

namespace PacketExteriorProfileApplication

open PacketExteriorGrid PacketExteriorScalarProfile

/- The finite energy of bounded, weighted progressions on the resonant exterior
has a uniform power saving at all sufficiently large packet lengths. -/
set_option maxHeartbeats 2500000 in
theorem eventually_masked_progression_energy_le {ι : Type*} {T : ℝ} (hT : 0 ≤ T)
    (hTailEarly : ∀ m : ℕ, volume.real (packetTailRegion m ((m : ℝ)/32)) ≤
      Real.exp (-(m : ℝ)/2048))
    (hTailLate : ∀ m : ℕ, volume.real (packetTailRegion m ((m : ℝ)/2 - 4*Real.pi)) ≤
      T*Real.exp (-(13/50 : ℝ)*(m : ℝ)*Real.log 2)) :
    ∃ K > 0, ∀ᶠ n : ℕ in atTop,
      ∀ (D P : ℕ) (I : ℕ → Finset ι) (start length : ℕ → ι → ℕ)
        (c : ℕ → ι → ℂ) (W : ℝ) (R : Set ℝ),
        (D : ℝ) ≤ (n : ℝ)^(9/16 : ℝ) → 2*D ≤ n → P = ⌊(n : ℝ)^(2/7 : ℝ)⌋₊ →
        0 ≤ W → MeasurableSet R →
        (∀ t ∈ R, ¬ ∃ q a : ℕ, 1 ≤ q ∧ q ≤ P ∧ a ≤ q ∧ Nat.Coprime a q ∧
          |t - (a : ℝ)/(q : ℝ)| ≤ (P : ℝ)/((q : ℝ)*(n : ℝ))) →
        (∀ t ∈ R, (packetLength n : ℝ)/2 < dyadicCosineSum (packetLength n) t) →
        (∀ d ∈ Icc 1 D, ∀ i ∈ I d, length d i ≤ n/d) →
        (∀ d ∈ Icc 1 D, (∑ i ∈ I d, ‖c d i‖) ≤ W) →
        (∫ t in (0:ℝ)..1, R.indicator (fun x =>
          ‖∑ d ∈ Icc 1 D, ∑ i ∈ I d,
            c d i * PacketDyadicKernel.progression d (start d i) (length d i) x‖^2) t) ≤
          K*W^2*(1+Real.log (n : ℝ))^5*(n : ℝ)^(1-saving) := by
  obtain ⟨K, hK, hProfile⟩ := center_profile_le hT hTailEarly hTailLate
  refine ⟨K, hK, ?_⟩
  filter_upwards [hProfile, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  intro D P I start length c W R hD hDN hP hW hR hExt hRes hlength hcoef
  exact (PacketPressureGlue.energy_le_center_profile hn1 hDN I start length c W hW
    hlength hcoef R hR hExt).trans (hn D P (R ∩ Set.Ioc (0 : ℝ) 1) W hD hP (fun t ht => hRes t ht.1))

end PacketExteriorProfileApplication

section
open Finset Filter
namespace DyadicMixedB4DivisorGrowth

noncomputable section

/- Adapted from goldbach-proofs PR #2468, revision
3d9be84b446f4e30f46b52e1c83dc7e49e4535d9 (Apache-2.0). -/
set_option maxHeartbeats 2500000 in
theorem divisorPower (K : ℕ) (hK : 0<K) :
    ∃ C : ℝ,1≤C ∧ ∀ n : ℕ, 0<n → (n.divisors.card:ℝ)^K ≤ C*n := by
  have hl := (isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) K (by norm_num : (1:ℝ)<2)).bound (by norm_num : (0:ℝ)<1)
  obtain ⟨E,hE⟩ := eventually_atTop.mp hl
  let c : ℝ := (2:ℝ)^K*((E:ℝ)+1)^K
  have hc : 1≤c := by
    dsimp [c]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) E]))
  have small (e : ℕ) : ((e:ℝ)+1)^K ≤ c*(2:ℝ)^e := by
    by_cases he : e<E
    · have hle : ((e:ℝ)+1)^K ≤ ((E:ℝ)+1)^K := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show e+1≤E+1 by omega)) _
      have h2 : (1:ℝ)≤2^K := one_le_pow₀ (by norm_num)
      have h3 : (1:ℝ)≤2^e := one_le_pow₀ (by norm_num)
      exact hle.trans ((le_mul_of_one_le_left (by positivity) h2).trans (le_mul_of_one_le_right (by positivity) h3))
    · have hs := hE (e+1) (by omega)
      simp only [Function.comp_apply,Real.norm_eq_abs,Nat.cast_add,Nat.cast_one,abs_of_nonneg (pow_nonneg (by positivity : 0≤(e:ℝ)+1) K),abs_of_nonneg (pow_nonneg (by norm_num : (0:ℝ)≤2) (e+1)),one_mul,pow_succ] at hs
      rw [abs_of_nonneg (by positivity)] at hs
      have hK1 : (2:ℝ)≤2^K := by simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hK)
      have hE1 : (1:ℝ)≤((E:ℝ)+1)^K := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) E])
      have hc2 : (2:ℝ)≤c := hK1.trans (le_mul_of_one_le_right (by positivity) hE1)
      exact hs.trans (by nlinarith [mul_le_mul_of_nonneg_right hc2 (by positivity : 0≤(2:ℝ)^e)])
  let P : ℕ := 2^K
  refine ⟨c^P,one_le_pow₀ hc,?_⟩
  intro n hn
  have hprod : (∏ p ∈ n.primeFactors,(p:ℝ)^(n.factorization p))=n := by
    exact_mod_cast (by simpa [Finsupp.prod,Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn.ne' :
      (∏ p ∈ n.primeFactors,p^(n.factorization p))=n)
  have hlocal (p : ℕ) (hp : p∈n.primeFactors) :
      ((n.factorization p:ℝ)+1)^K ≤ (if p<P then c else 1)*(p:ℝ)^(n.factorization p) := by
    have h2 : (2:ℝ)≤p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    split_ifs with h
    · exact (small _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h2 _) (by linarith))
    · rw [one_mul]
      have he : ∀ e : ℕ,(e:ℝ)+1 ≤ (2:ℝ)^e := by
        intro e; induction e with
        | zero => norm_num
        | succ e ih => push_cast; rw [pow_succ]; linarith [show (0:ℝ)≤e by positivity]
      calc
        _ ≤ ((2:ℝ)^n.factorization p)^K := pow_le_pow_left₀ (by positivity) (he _) _
        _ = ((2:ℝ)^K)^n.factorization p := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show 2^K≤p by omega)) _
  have hcount : ((n.primeFactors.filter (·<P)).card)≤P := by
    have : n.primeFactors.filter (·<P)⊆range P := fun _ h => mem_range.mpr (mem_filter.mp h).2
    simpa using card_le_card this
  have hfactor : (∏ p ∈ n.primeFactors, if p<P then c else 1)≤c^P := by
    rw [←prod_filter,prod_const]; exact pow_le_pow_right₀ hc hcount
  rw [Nat.card_divisors hn.ne',Nat.cast_prod,←prod_pow]
  simp only [Nat.cast_add,Nat.cast_one]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p<P then c else 1)*(p:ℝ)^(n.factorization p) :=
      prod_le_prod₀ (fun _ _ => by positivity) hlocal
    _ ≤ _ := by rw [prod_mul_distrib,hprod]; exact mul_le_mul_of_nonneg_right hfactor (by positivity)

end
end DyadicMixedB4DivisorGrowth
end


section

/- Extends the geometric Type-I energy argument in the registered FrontierVaughanType1Elimination:
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/e7edc638783613411eb99e35a1eb7215d27b25e7/lean/Conjectures/Goldbach/FrontierVaughanType1Elimination.lean
-/

open MeasureTheory ArithmeticFunction Filter
open scoped BigOperators ArithmeticFunction zeta Moebius

namespace PacketMediumTypeIExterior
open GoldbachVaughan
noncomputable section

set_option maxHeartbeats 2500000 in
private theorem type1_convolution_energies_at_distance (n U : ℕ) (hn : 1 ≤ n) (hUn : U^2 ≤ n)
    (s : Set ℝ) (hs : MeasurableSet s) (δ : ℝ) (hδ : 0 < δ) (hδhalf : δ ≤ 1/2)
    (hcut : ∀ d ∈ Finset.Icc 1 (U^2), ∀ t ∈ Set.Icc (0:ℝ) 1, t ∈ s →
      δ ≤ |(d : ℝ)*t - (round ((d : ℝ)*t) : ℝ)|)
    (K : ℝ) (hscale : (((U^2 : ℕ) : ℝ)^2) * (1 / (2 * δ)) ≤ K) :
    let B := K * (Real.log (n : ℝ))^2
    (∫ t in s ∩ Set.Ioc (0:ℝ) 1,
        ‖exponentialSum n (fun k => (low U (μ : ArithmeticFunction ℝ) * ArithmeticFunction.log) k) t‖^2)
      ≤ 4 * B ∧
    (∫ t in s ∩ Set.Ioc (0:ℝ) 1,
        ‖exponentialSum n (fun k => (low U (μ : ArithmeticFunction ℝ) * low U Λ *
          (ζ : ArithmeticFunction ℝ)) k) t‖^2) ≤ B := by
  intro B
  let P := fun d j : ℕ => fun t : ℝ =>
    Complex.exp (((2 * Real.pi * (j : ℝ) * ((d : ℝ) * t) : ℝ) : ℂ) * Complex.I)
  let M := fun d t => ∑ j ∈ Finset.Icc 1 (n/d), (Real.log (j : ℝ) : ℂ) * P d j t
  let Z := fun d t => ∑ j ∈ Finset.Icc 1 (n/d), P d j t
  have hmCont (d : ℕ) : Continuous (M d) := by dsimp [M,P]; fun_prop
  have hzCont (d : ℕ) : Continuous (Z d) := by dsimp [Z,P]; fun_prop
  have hnn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnn
  have logTrunc (d : ℕ) : 0 ≤ Real.log ((n/d : ℕ) : ℝ) ∧
      Real.log ((n/d : ℕ) : ℝ) ≤ Real.log (n : ℝ) := by
    by_cases hh : n/d = 0
    · simp [hh, hnlog]
    · have hp : 1 ≤ n/d := Nat.pos_of_ne_zero hh
      have hp' : (1 : ℝ) ≤ ((n/d : ℕ) : ℝ) := by exact_mod_cast hp
      exact ⟨Real.log_nonneg hp', Real.log_le_log (by positivity) (by exact_mod_cast Nat.div_le_self n d)⟩
  have hM (d : ℕ) (hd : d ∈ Finset.Icc 1 (U^2)) :
      (∫ t in s ∩ Set.Ioc (0:ℝ) 1, ‖M d t‖^2) ≤
        4 * (Real.log (n : ℝ))^2 * (1 / (2 * δ)) := by
    have h := goldbach_log_exponential_tail_l2 (n/d) d (Finset.mem_Icc.mp hd).1
      δ hδ hδhalf s hs (hcut d hd)
    rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator hs, Set.inter_comm] at h
    refine h.trans ?_
    calc
      _ ≤ 2 * (Real.log (n : ℝ))^2 / δ :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (logTrunc d).1 (logTrunc d).2 2)
            (by norm_num)) hδ.le
      _ = _ := by field_simp <;> ring
  have hZ (d : ℕ) (hd : d ∈ Finset.Icc 1 (U^2)) :
      (∫ t in s ∩ Set.Ioc (0:ℝ) 1, ‖Z d t‖^2) ≤ (1 / (2 * δ)) := by
    have h := goldbach_positive_exponential_tail_l2 (n/d) d (Finset.mem_Icc.mp hd).1
      δ hδ hδhalf s hs (hcut d hd)
    rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator hs, Set.inter_comm] at h
    exact h
  have hUle : U ≤ U^2 := by nlinarith
  have hMoeZero (d : ℕ) (hd : U^2 < d) : low U (μ : ArithmeticFunction ℝ) d = 0 := by
    simp [low, not_le_of_gt (hUle.trans_lt hd)]
  have hMoeAbs (d : ℕ) : |low U (μ : ArithmeticFunction ℝ) d| ≤ 1 := by
    by_cases hd : d ≤ U
    · have h : |((μ d : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := d)
      simpa [low, hd] using h
    · simp [low, hd]
  have hEqM : exponentialSum n (fun k => (low U (μ : ArithmeticFunction ℝ) * ArithmeticFunction.log) k) =
      fun t => ∑ d ∈ Finset.Icc 1 (U^2), (low U (μ : ArithmeticFunction ℝ) d : ℂ) * M d t := by
    funext t
    simpa only [exponentialSum, M, P, ArithmeticFunction.log_apply, mul_assoc] using
      finite_dirichlet_exponential n (U^2) (low U (μ : ArithmeticFunction ℝ))
        ArithmeticFunction.log t
        (fun x => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)) hMoeZero
  have hEqZ : exponentialSum n (fun k => (low U (μ : ArithmeticFunction ℝ) * low U Λ *
      (ζ : ArithmeticFunction ℝ)) k) = fun t => ∑ d ∈ Finset.Icc 1 (U^2),
        ((low U (μ : ArithmeticFunction ℝ) * low U Λ) d : ℂ) * Z d t := by
    funext t
    unfold exponentialSum
    rw [finite_dirichlet_exponential n (U^2) (low U (μ : ArithmeticFunction ℝ) * low U Λ)
      (ζ : ArithmeticFunction ℝ) t
      (fun x => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)) (typeI_coeff_zero_above_square U)]
    apply Finset.sum_congr rfl
    intro d _
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hj₀ : j ≠ 0 := (show 0 < j from (Finset.mem_Icc.mp hj).1).ne'
    simp [P, mul_assoc, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hj₀]
  constructor
  · have h := weighted_restricted_energy (U^2) s (low U (μ : ArithmeticFunction ℝ)) M
      1 (4 * (Real.log (n : ℝ))^2 * (1 / (2 * δ))) (by norm_num) (by positivity)
      (fun d _ => hMoeAbs d) (fun d _ => hmCont d) hM
    rw [hEqM]
    refine h.trans ?_
    dsimp [B]
    calc
      _ = (4 * (Real.log (n : ℝ))^2) * ((((U^2 : ℕ) : ℝ)^2) * (1 / (2 * δ))) := by ring
      _ ≤ _ := by
        simpa only [mul_assoc, mul_left_comm, mul_comm] using
          mul_le_mul_of_nonneg_left hscale (by positivity : 0 ≤ 4 * (Real.log (n : ℝ))^2)
  · have hcoeff (d : ℕ) (hd : d ∈ Finset.Icc 1 (U^2)) :
          |(low U (μ : ArithmeticFunction ℝ) * low U Λ) d| ≤ Real.log (n : ℝ) := by
      have hd₀ : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
      have hdn : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).2.trans hUn
      exact (typeI_coeff_abs_le_log U d).trans (Real.log_le_log hd₀ hdn)
    have h := weighted_restricted_energy (U^2) s
      (fun k => (low U (μ : ArithmeticFunction ℝ) * low U Λ) k) Z
      (Real.log (n : ℝ)) ((1 / (2 * δ))) hnlog (by positivity)
      hcoeff (fun d _ => hzCont d) hZ
    rw [hEqZ]
    refine h.trans ?_
    dsimp [B]
    calc
      _ = (((U^2 : ℕ) : ℝ)^2 * (1 / (2 * δ))) * (Real.log (n : ℝ))^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hscale (sq_nonneg _)



set_option maxHeartbeats 2500000 in
def cap (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (2/7 : ℝ)⌋₊

set_option maxHeartbeats 2500000 in
def cutoff (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1/16 : ℝ)⌋₊

set_option maxHeartbeats 2500000 in
def arcs (n : ℕ) : Set ℝ := {t : ℝ | ∃ q a : ℕ,
  1 ≤ q ∧ q ≤ cap n ∧ a ≤ q ∧ a.Coprime q ∧
    |t - (a : ℝ) / q| ≤ (cap n : ℝ) / ((q : ℝ) * n)}

set_option maxHeartbeats 2500000 in
def typeII (n m : ℕ) : ℝ :=
  ∑ a ∈ m.divisors.filter (fun a => cutoff n < a ∧ cutoff n < m / a),
    (∑ d ∈ a.divisors.filter (fun d => cutoff n < d), (μ d : ℝ)) * Λ (m / a)

set_option maxHeartbeats 2500000 in
private theorem arcs_measurable (n : ℕ) : MeasurableSet (arcs n) := by
  let Index := {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ cap n ∧ p.2 ≤ p.1 ∧ p.2.Coprime p.1}
  have hcover : arcs n = ⋃ i : Index,
      {t : ℝ | |t - (i.val.2 : ℝ) / i.val.1| ≤ (cap n : ℝ) / ((i.val.1 : ℝ) * n)} := by
    ext t
    constructor
    · rintro ⟨q, a, hq, hcap, ha, hcop, ht⟩
      exact Set.mem_iUnion.mpr ⟨⟨(q, a), hq, hcap, ha, hcop⟩, ht⟩
    · intro ht
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ht
      exact ⟨i.val.1, i.val.2, i.property.1, i.property.2.1, i.property.2.2.1,
        i.property.2.2.2, hi⟩
  rw [hcover]
  exact MeasurableSet.iUnion fun _ =>
    (isClosed_le (continuous_abs.comp (continuous_id.sub continuous_const))
      continuous_const).measurableSet

set_option maxHeartbeats 2500000 in
private theorem short_truncation_pointwise (n U : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    ‖exponentialSum n (low U Λ) t‖ ≤ ((U : ℝ) + 1) * Real.log (n : ℝ) := by
  let I := (Finset.range (n + 1)).filter (fun k => k ≤ U)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hIL : I ⊆ Finset.range (U + 1) := fun k hk =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2)
  have hcard : (I.card : ℝ) ≤ (U : ℝ) + 1 := by
    have h := Finset.card_le_card hIL
    rw [Finset.card_range] at h
    exact_mod_cast h
  have hsum : (∑ k ∈ Finset.range (n + 1), low U Λ k) = ∑ k ∈ I, Λ k := by
    dsimp only [I]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k ≤ U <;> simp [low, hk]
  have hnon (k : ℕ) : 0 ≤ low U Λ k := by
    by_cases hk : k ≤ U <;> simp [low, hk, vonMangoldt_nonneg]
  unfold exponentialSum
  calc
    _ ≤ ∑ k ∈ Finset.range (n + 1),
        ‖(low U Λ k : ℂ) * Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I)‖ :=
      norm_sum_le _ _
    _ = ∑ k ∈ Finset.range (n + 1), low U Λ k := by
      simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (hnon _), mul_one]
    _ = ∑ k ∈ I, Λ k := hsum
    _ ≤ ∑ _k ∈ I, Real.log (n : ℝ) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkn := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
      exact vonMangoldt_le_log.trans (by
        by_cases hk0 : k = 0
        · simpa [hk0] using Real.log_nonneg hnR
        · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hk0) (by exact_mod_cast hkn))
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (Real.log_nonneg hnR)

set_option maxHeartbeats 2500000 in
private theorem exterior_parameters {n : ℕ} (hn : 1 ≤ n) (hP : (2 : ℝ) ≤ (n : ℝ)^(2/7 : ℝ)) :
    let P := cap n
    let U := cutoff n
    let δ : ℝ := (P : ℝ) / (2 * n)
    U^2 ≤ P ∧ P ≤ n ∧ 0 < δ ∧ δ ≤ 1/2 ∧ δ ≤ (P : ℝ) / n ∧
      (((U^2 : ℕ) : ℝ)^2) * (1 / (2 * δ)) ≤ 2 * (n : ℝ)^(27/28 : ℝ) := by
  intro P U δ
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := zero_lt_one.trans_le hn1
  have hUR : (U : ℝ) ≤ (n : ℝ)^(1/16 : ℝ) := Nat.floor_le (Real.rpow_nonneg hnp.le _)
  have hPR : (P : ℝ) ≤ (n : ℝ)^(2/7 : ℝ) := Nat.floor_le (Real.rpow_nonneg hnp.le _)
  have hPfloor : (n : ℝ)^(2/7 : ℝ) < (P : ℝ) + 1 := Nat.lt_floor_add_one _
  have hPlow : (n : ℝ)^(2/7 : ℝ) / 2 ≤ (P : ℝ) := by linarith only [hP, hPfloor]
  have hPpos : (0 : ℝ) < P := by linarith only [hPlow, hP]
  have hPn : (P : ℝ) ≤ n := hPR.trans (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (2/7 : ℝ) ≤ 1))
  have hUP : U^2 ≤ P := by
    change U^2 ≤ ⌊(n : ℝ)^(2/7 : ℝ)⌋₊
    apply Nat.le_floor
    push_cast
    calc
      _ ≤ ((n : ℝ)^(1/16 : ℝ))^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hUR _
      _ = (n : ℝ)^(1/8 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hnp.le]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hU4 : (((U^2 : ℕ) : ℝ)^2) ≤ (n : ℝ)^(1/4 : ℝ) := by
    push_cast
    rw [← pow_mul]
    calc
      _ ≤ ((n : ℝ)^(1/16 : ℝ))^(2*2 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) hUR _
      _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hnp.le]; norm_num
  have hδpos : 0 < δ := div_pos hPpos (by positivity)
  have hδhalf : δ ≤ 1/2 := by
    change (P : ℝ)/(2*n) ≤ 1/2
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2*n)).mpr
    linarith only [hPn]
  have hδle : δ ≤ (P : ℝ) / n :=
    div_le_div_of_nonneg_left hPpos.le hnp (by linarith)
  have hδinv : 1 / (2 * δ) = (n : ℝ) / P := by
    dsimp only [δ]
    field_simp [hnp.ne', hPpos.ne'] <;> ring
  have hquotient : (n : ℝ) / P ≤ 2 * (n : ℝ)^(5/7 : ℝ) := by
    calc
      _ ≤ (n : ℝ) / ((n : ℝ)^(2/7 : ℝ)/2) :=
        div_le_div_of_nonneg_left hnp.le (by positivity) hPlow
      _ = 2 * ((n : ℝ)^(1 : ℝ) / (n : ℝ)^(2/7 : ℝ)) := by
        rw [div_div_eq_mul_div, Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_sub hnp]; norm_num
  refine ⟨hUP, by exact_mod_cast hPn, hδpos, hδhalf, hδle, ?_⟩
  rw [hδinv]
  calc
    _ ≤ (n : ℝ)^(1/4 : ℝ) * (2*(n : ℝ)^(5/7 : ℝ)) :=
      mul_le_mul hU4 hquotient (by positivity) (by positivity)
    _ = 2 * ((n : ℝ)^(1/4 : ℝ) * (n : ℝ)^(5/7 : ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hnp]; norm_num

/- Exterior energy of the terms of Vaughan's identity omitted by its Type-II sum. -/
set_option maxHeartbeats 2500000 in
theorem exterior_remainder_energy {n : ℕ} (hn : 1 ≤ n) (hP : (2 : ℝ) ≤ (n : ℝ)^(2/7 : ℝ)) :
    (∫ t in (arcs n)ᶜ ∩ Set.Ioc (0 : ℝ) 1,
      ‖exponentialSum n Λ t - exponentialSum n (typeII n) t‖^2)
        ≤ 42 * (n : ℝ)^(27/28 : ℝ) * (Real.log (n : ℝ))^2 := by
  let P := cap n
  let U := cutoff n
  let s := (arcs n)ᶜ
  let δ : ℝ := (P : ℝ) / (2*n)
  let K := 2 * (n : ℝ)^(27/28 : ℝ)
  let a := exponentialSum n (low U Λ)
  let b := exponentialSum n (fun k => (low U (μ : ArithmeticFunction ℝ) * ArithmeticFunction.log) k)
  let c := exponentialSum n (fun k => (low U (μ : ArithmeticFunction ℝ) * low U Λ *
    (ζ : ArithmeticFunction ℝ)) k)
  have hs : MeasurableSet s := (arcs_measurable n).compl
  have hnn : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hUP, hPn, hδ, hδhalf, hδle, hscale⟩ := exterior_parameters hn hP
  have hcut (d : ℕ) (hd : d ∈ Finset.Icc 1 (U^2)) (t : ℝ)
      (ht : t ∈ Set.Icc (0 : ℝ) 1) (hts : t ∈ s) :
      δ ≤ |(d : ℝ)*t - (round ((d : ℝ)*t) : ℝ)| :=
    hδle.trans (deep_arc_nearest_integer_distance n P P d t
      (by omega) (Finset.mem_Icc.mp hd).1
      ((Finset.mem_Icc.mp hd).2.trans hUP) ht hts).le
  obtain ⟨hb, hc⟩ := type1_convolution_energies_at_distance n U hn (hUP.trans hPn)
    s hs δ hδ hδhalf hcut K hscale
  have haC : Continuous a := exponentialSum_continuous ..
  have haI : IntervalIntegrable (fun t => ‖a t‖^2) volume (0 : ℝ) 1 := (haC.norm.pow 2).intervalIntegrable ..
  have haBound (t : ℝ) : ‖a t‖^2 ≤ 4 * (n : ℝ)^(27/28 : ℝ)*(Real.log (n : ℝ))^2 := by
    have hU : (U : ℝ) ≤ (n : ℝ)^(1/16 : ℝ) := Nat.floor_le (Real.rpow_nonneg (by positivity) _)
    have hOne : (1 : ℝ) ≤ (n : ℝ)^(1/16 : ℝ) := Real.one_le_rpow hnn (by norm_num)
    have hroot : (U : ℝ) + 1 ≤ 2*(n : ℝ)^(1/16 : ℝ) := by linarith only [hU, hOne]
    have hlog := Real.log_nonneg hnn
    have hpow : ((n : ℝ)^(1/16 : ℝ))^2 = (n : ℝ)^(1/8 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0:ℝ) ≤ n)]
      norm_num
    calc
      _ ≤ (((U : ℝ) + 1)*Real.log (n : ℝ))^2 :=
        pow_le_pow_left₀ (norm_nonneg _) (short_truncation_pointwise n U hn t) _
      _ ≤ ((2*(n : ℝ)^(1/16 : ℝ))*Real.log (n : ℝ))^2 := pow_le_pow_left₀
        (by positivity) (mul_le_mul_of_nonneg_right hroot hlog) _
      _ = 4*(n : ℝ)^(1/8 : ℝ)*(Real.log (n : ℝ))^2 := by
        rw [mul_pow, mul_pow, hpow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hnn (by norm_num : (1/8 : ℝ) ≤ 27/28))
          (by norm_num : (0 : ℝ) ≤ 4)) (sq_nonneg _)
  have ha : (∫ t in s ∩ Set.Ioc (0 : ℝ) 1, ‖a t‖^2) ≤
      4 * (n : ℝ)^(27/28 : ℝ)*(Real.log (n : ℝ))^2 := by
    rw [Set.inter_comm, ← setIntegral_indicator hs, ← intervalIntegral.integral_of_le zero_le_one]
    have hI : IntervalIntegrable (s.indicator (fun t => ‖a t‖^2)) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp haI).indicator hs)
    calc
      _ ≤ ∫ _t in (0 : ℝ)..1, 4 * (n : ℝ)^(27/28 : ℝ)*(Real.log (n : ℝ))^2 := by
        refine intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1) hI
          intervalIntegrable_const ?_
        intro t _
        by_cases hts : t ∈ s
        · rw [Set.indicator_of_mem hts]
          exact haBound t
        · rw [Set.indicator_of_notMem hts]
          positivity
      _ = _ := by simp
  change (∫ t in s ∩ Set.Ioc (0 : ℝ) 1,
      ‖exponentialSum n Λ t - exponentialSum n (typeII n) t‖^2) ≤ _
  simp_rw [show ∀ t : ℝ, exponentialSum n Λ t - exponentialSum n (typeII n) t =
      a t + b t - c t from fun t => exponential_vaughan_difference n U t]
  refine (restricted_energy_sub_three s a b c haC
    (exponentialSum_continuous ..) (exponentialSum_continuous ..)).trans ?_
  change (∫ t in s ∩ Set.Ioc (0:ℝ) 1, ‖b t‖^2) ≤ 4*(K*(Real.log (n : ℝ))^2) at hb
  change (∫ t in s ∩ Set.Ioc (0:ℝ) 1, ‖c t‖^2) ≤ K*(Real.log (n : ℝ))^2 at hc
  dsimp only [K] at hb hc
  linarith only [ha, hb, hc]

/- The omitted terms have an arbitrarily small logarithmically scaled energy on
the exterior of the exact denominator cap in the medium-bin task. -/
set_option maxHeartbeats 2500000 in
theorem remainder_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∫ t in (arcs n)ᶜ ∩ Set.Ioc (0 : ℝ) 1,
        ‖exponentialSum n Λ t - exponentialSum n (typeII n) t‖^2) ≤
      ε * (n : ℝ) / (1+Real.log (n : ℝ))^2 := by
  have hnInf := tendsto_natCast_atTop_atTop (R := ℝ)
  have hCap := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2/7)).comp hnInf).eventually_ge_atTop 2
  have hLog := (Real.tendsto_log_atTop.comp hnInf).eventually_ge_atTop 1
  have hSmall := ((isLittleO_log_rpow_rpow_atTop (4 : ℝ)
      (by norm_num : (0 : ℝ) < 1/28)).comp_tendsto hnInf).bound
        (show 0 < ε/168 by positivity)
  filter_upwards [eventually_ge_atTop 1, hCap, hLog, hSmall] with n hn hcap hlog hsmall
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := zero_lt_one.trans_le hn1
  change (2 : ℝ) ≤ (n : ℝ)^(2/7 : ℝ) at hcap
  change (1 : ℝ) ≤ Real.log (n : ℝ) at hlog
  have hlog0 := (zero_le_one : (0 : ℝ) ≤ 1).trans hlog
  have hsmall' : (Real.log (n : ℝ))^4 ≤ (ε/168)*(n : ℝ)^(1/28 : ℝ) := by
    have hBound : |(Real.log (n : ℝ))^(4 : ℝ)| ≤ (ε/168)*(n : ℝ)^(1/28 : ℝ) := by
      simpa only [Function.comp_apply, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg hnp.le (1/28 : ℝ))] using hsmall
    have hPow : (Real.log (n : ℝ))^(4 : ℝ) = (Real.log (n : ℝ))^(4 : ℕ) := by
      exact Real.rpow_natCast _ 4
    rw [hPow] at hBound
    exact (le_abs_self _).trans hBound
  refine (exterior_remainder_energy hn hcap).trans ?_
  apply (le_div_iff₀ (by positivity : 0 < (1+Real.log (n : ℝ))^2)).mpr
  calc
    _ ≤ (42*(n : ℝ)^(27/28 : ℝ)*(Real.log (n : ℝ))^2) * (2*Real.log (n : ℝ))^2 := by
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith only [hlog]) 2) (by positivity)
    _ = (168*(n : ℝ)^(27/28 : ℝ))*(Real.log (n : ℝ))^4 := by ring
    _ ≤ (168*(n : ℝ)^(27/28 : ℝ))*((ε/168)*(n : ℝ)^(1/28 : ℝ)) :=
      mul_le_mul_of_nonneg_left hsmall' (by positivity)
    _ = ε * (n : ℝ) := by
      calc
        _ = ε*((n : ℝ)^(27/28 : ℝ)*(n : ℝ)^(1/28 : ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add hnp]; norm_num

end
end PacketMediumTypeIExterior

end

section

open Finset ArithmeticFunction
open scoped Moebius

namespace PacketShortPrimeProgressions

set_option maxHeartbeats 2500000 in
def primesAtStep (n U s : ℕ) : Finset ℕ :=
  s.divisors.filter fun p => p.Prime ∧ U < p ∧ p ≤ n.sqrt ∧ s/p ≤ U

set_option maxHeartbeats 2500000 in
def firstIndex (U s p : ℕ) : ℕ := U/(s/p)+1

set_option maxHeartbeats 2500000 in
def length (n U s p : ℕ) : ℕ := n/s-U/(s/p)

set_option maxHeartbeats 2500000 in
noncomputable def coefficient (s p : ℕ) : ℂ :=
  -(μ (s/p) : ℂ) * (Real.log (p:ℝ) : ℂ)

set_option maxHeartbeats 2500000 in
theorem length_le (n U s p : ℕ) : length n U s p ≤ n/s := Nat.sub_le _ _

/- At a fixed progression step s, the possible prime factors p divide s.
Their log weights, even after taking absolute values, sum to at most log s. -/
set_option maxHeartbeats 2500000 in
theorem coefficient_budget {n U s : ℕ} (hs : 0 < s) (hsn : s ≤ n) :
    (∑ p ∈ primesAtStep n U s, ‖coefficient s p‖) ≤ Real.log (n:ℝ) := by
  classical
  have hterm (p : ℕ) (hp : p ∈ primesAtStep n U s) :
      ‖coefficient s p‖ ≤ vonMangoldt p := by
    have hpPrime := (mem_filter.mp hp).2.1
    have hpLog : 0 ≤ Real.log (p:ℝ) := Real.log_natCast_nonneg p
    have hMu : |(μ (s/p) : ℝ)| ≤ 1 := by
      rw [← Int.cast_abs]
      exact_mod_cast abs_moebius_le_one (n := s/p)
    rw [coefficient,norm_mul,norm_neg,Complex.norm_intCast,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg hpLog,vonMangoldt_apply_prime hpPrime]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hMu hpLog
  calc
    _ ≤ ∑ p ∈ primesAtStep n U s, vonMangoldt p := sum_le_sum hterm
    _ ≤ ∑ p ∈ s.divisors, vonMangoldt p := sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) (fun _ _ _ => vonMangoldt_nonneg)
    _ = Real.log (s:ℝ) := vonMangoldt_sum
    _ ≤ _ := Real.log_le_log (by exact_mod_cast hs) (by exact_mod_cast hsn)


set_option maxHeartbeats 2500000 in
def smallPrimes (n U : ℕ) : Finset ℕ :=
  (Ioc U n.sqrt).filter Nat.Prime

/- Group a double sum over a short divisor and a prime by their product.
A divisor of the new step recovers the original short divisor exactly. -/
set_option maxHeartbeats 2500000 in
theorem step_reindex {A : Type*} [AddCommMonoid A] (n U : ℕ) (F : ℕ → ℕ → A) :
    (∑ p ∈ smallPrimes n U, ∑ d ∈ Finset.Icc 1 U, F (d*p) p) =
      ∑ s ∈ Finset.Icc 1 (U*n.sqrt), ∑ p ∈ primesAtStep n U s, F s p := by
  classical
  simp only [Finset.sum_sigma']
  apply Finset.sum_nbij'
    (fun a : Σ _ : ℕ, ℕ => (⟨a.2*a.1,a.1⟩ : Σ _ : ℕ, ℕ))
    (fun a : Σ _ : ℕ, ℕ => (⟨a.2,a.1/a.2⟩ : Σ _ : ℕ, ℕ))
  · rintro ⟨p,d⟩ h
    obtain ⟨hp,hd⟩ := mem_sigma.mp h
    obtain ⟨hpI,hpPrime⟩ := mem_filter.mp hp
    obtain ⟨hpU,hpN⟩ := mem_Ioc.mp hpI
    obtain ⟨hd0,hdU⟩ := Finset.mem_Icc.mp hd
    have hp0 := hpPrime.pos
    refine mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd0 hp0,
      Nat.mul_le_mul hdU hpN⟩,?_⟩
    unfold primesAtStep
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨d,Nat.mul_comm _ _⟩,
      (Nat.mul_pos hd0 hp0).ne'⟩,hpPrime,hpU,hpN,by simpa [Nat.mul_div_cancel d hp0] using hdU⟩
  · rintro ⟨s,p⟩ h
    obtain ⟨hs,hp⟩ := mem_sigma.mp h
    obtain ⟨hpD,hpPrime,hpU,hpN,hpS⟩ := mem_filter.mp hp
    obtain ⟨hps,hs0⟩ := Nat.mem_divisors.mp hpD
    have hpLE := Nat.le_of_dvd (Nat.pos_of_ne_zero hs0) hps
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpU,hpN⟩,hpPrime⟩,
      Finset.mem_Icc.mpr ⟨Nat.div_pos hpLE hpPrime.pos,hpS⟩⟩
  · rintro ⟨p,d⟩ h
    have hp := (mem_filter.mp (mem_sigma.mp h).1).2
    change (⟨p,(d*p)/p⟩ : Σ _ : ℕ, ℕ) = ⟨p,d⟩
    rw [Nat.mul_div_cancel _ hp.pos]
  · rintro ⟨s,p⟩ h
    have hpD := (Nat.mem_divisors.mp (mem_filter.mp (mem_sigma.mp h).2).1).1
    change (⟨(s/p)*p,p⟩ : Σ _ : ℕ, ℕ) = ⟨s,p⟩
    rw [Nat.div_mul_cancel hpD]
  · intro _ _
    rfl

/- The divisor sum over a positive product, written as the corresponding
finite hyperbola. The weight may depend on the product and first factor. -/
set_option maxHeartbeats 2500000 in
theorem divisor_sum_eq_nested {A : Type*} [AddCommMonoid A]
    (N : ℕ) (F : ℕ → ℕ → A) :
    (∑ a ∈ Finset.Icc 1 N, ∑ d ∈ a.divisors, F a d) =
      ∑ d ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (N/d), F (d*k) d := by
  classical
  simp only [Finset.sum_sigma']
  apply Finset.sum_nbij'
    (fun a : Σ _ : ℕ, ℕ => (⟨a.2,a.1/a.2⟩ : Σ _ : ℕ, ℕ))
    (fun a : Σ _ : ℕ, ℕ => (⟨a.1*a.2,a.1⟩ : Σ _ : ℕ, ℕ))
  · rintro ⟨a,d⟩ h
    obtain ⟨ha,hd⟩ := mem_sigma.mp h
    obtain ⟨ha0,haN⟩ := Finset.mem_Icc.mp ha
    obtain ⟨hdA,haNe⟩ := Nat.mem_divisors.mp hd
    have hd0 := Nat.pos_of_dvd_of_pos hdA ha0
    have hdLE := Nat.le_of_dvd ha0 hdA
    exact mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd0,hdLE.trans haN⟩,
      Finset.mem_Icc.mpr ⟨Nat.div_pos hdLE hd0,Nat.div_le_div_right haN⟩⟩
  · rintro ⟨d,k⟩ h
    obtain ⟨hd,hk⟩ := mem_sigma.mp h
    obtain ⟨hd0,hdN⟩ := Finset.mem_Icc.mp hd
    obtain ⟨hk0,hkN⟩ := Finset.mem_Icc.mp hk
    have hp : 0 < d*k := Nat.mul_pos hd0 hk0
    exact mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hp,by
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le hd0).mp hkN⟩,
      Nat.mem_divisors.mpr ⟨⟨k,rfl⟩,hp.ne'⟩⟩
  · rintro ⟨a,d⟩ h
    have hd := (Nat.mem_divisors.mp (mem_sigma.mp h).2).1
    change (⟨d*(a/d),d⟩ : Σ _ : ℕ, ℕ) = ⟨a,d⟩
    rw [Nat.mul_div_cancel' hd]
  · rintro ⟨d,k⟩ h
    have hd0 := (Finset.mem_Icc.mp (mem_sigma.mp h).1).1
    change (⟨d,d*k/d⟩ : Σ _ : ℕ, ℕ) = ⟨d,k⟩
    rw [Nat.mul_div_cancel_left _ hd0]
  · rintro ⟨a,d⟩ h
    have hd := (Nat.mem_divisors.mp (mem_sigma.mp h).2).1
    change F a d = F (d*(a/d)) d
    rw [Nat.mul_div_cancel' hd]

end PacketShortPrimeProgressions
end

section

open Finset ArithmeticFunction
open scoped Moebius

namespace PacketShortPrimeSpectrum

set_option maxHeartbeats 2500000 in
noncomputable def tail (U a : ℕ) : ℂ :=
  ∑ d ∈ a.divisors.filter (fun d => U < d), (μ d : ℂ)

set_option maxHeartbeats 2500000 in
private theorem tail_eq_neg_short {U a : ℕ} (hU : 1 ≤ U) (ha : U < a) :
    tail U a = -(∑ d ∈ a.divisors.filter (fun d => d ≤ U), (μ d : ℂ)) := by
  classical
  have hane : a ≠ 1 := by omega
  have hz : ∑ d ∈ a.divisors, μ d = 0 := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply_ne hane]
  have hzC : (∑ d ∈ a.divisors, (μ d : ℂ)) = 0 := by exact_mod_cast hz
  have h := sum_filter_add_sum_filter_not (a.divisors) (fun d => U < d) (fun d => (μ d:ℂ))
  simp only [not_lt] at h
  rw [hzC] at h
  exact eq_neg_of_add_eq_zero_left h

set_option maxHeartbeats 2500000 in
private theorem divisor_tail_reindex (N U : ℕ) (hU : 1 ≤ U) (f : ℕ → ℂ) :
    (∑ a ∈ Ioc U N, tail U a * f a) =
      ∑ d ∈ Finset.Icc 1 U, (-(μ d : ℂ)) * ∑ k ∈ Ioc (U/d) (N/d), f (d*k) := by
  classical
  let H := fun a d => if U < a ∧ d ≤ U then (-(μ d:ℂ)) * f a else 0
  have hLeft :
      (∑ a ∈ Ioc U N, tail U a * f a) = ∑ a ∈ Finset.Icc 1 N, ∑ d ∈ a.divisors, H a d := by
    have hs : (Finset.Icc 1 N).filter (fun a => U<a) = Ioc U N := by
      ext a
      simp only [mem_filter,Finset.mem_Icc,mem_Ioc]
      omega
    rw [←hs,sum_filter]
    apply sum_congr rfl
    intro a _
    by_cases ha : U < a
    · rw [if_pos ha,tail_eq_neg_short hU ha,neg_mul,Finset.sum_mul,← sum_neg_distrib]
      simp only [H,ha,true_and,← sum_filter,neg_mul]
    · simp [H,ha]
  rw [hLeft,PacketShortPrimeProgressions.divisor_sum_eq_nested]
  have hInner (d : ℕ) (hd : d ∈ Finset.Icc 1 N) :
      (∑ k ∈ Finset.Icc 1 (N/d), H (d*k) d) =
        if d≤U then (-(μ d:ℂ)) * (∑ k ∈ Ioc (U/d) (N/d), f (d*k)) else 0 := by
    have hd0 : 0 < d := (Finset.mem_Icc.mp hd).1
    by_cases hdu : d≤U
    · have hCompare (k : ℕ) : U < d*k ↔ U/d < k := by
        rw [Nat.mul_comm d k]
        exact (Nat.div_lt_iff_lt_mul hd0).symm
      have hs : (Finset.Icc 1 (N/d)).filter (fun k => U/d<k) = Ioc (U/d) (N/d) := by
        ext k
        constructor
        · intro hk
          obtain ⟨hkI,hkU⟩ := mem_filter.mp hk
          exact mem_Ioc.mpr ⟨hkU,(Finset.mem_Icc.mp hkI).2⟩
        · intro hk
          obtain ⟨hkU,hkN⟩ := mem_Ioc.mp hk
          exact mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Nat.zero_le (U/d)).trans_lt hkU,hkN⟩,hkU⟩
      simp only [H,hdu,and_true,hCompare,if_pos,Finset.mul_sum]
      rw [←sum_filter,hs]
    · simp [H,hdu]
  rw [sum_congr rfl hInner,← sum_filter]
  have hsub : (Finset.Icc 1 N).filter (fun d => d≤U) ⊆ Finset.Icc 1 U := by
    intro d hd
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (mem_filter.mp hd).1).1,(mem_filter.mp hd).2⟩
  refine sum_subset hsub (fun d hU' hN' => ?_)
  have hlarge : N < d := by
    simp only [mem_filter,Finset.mem_Icc] at hN' hU'
    omega
  simp [Nat.div_eq_of_lt hlarge]

set_option maxHeartbeats 2500000 in
noncomputable def phase (m : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (((2*Real.pi*(m:ℝ)*t:ℝ):ℂ)*Complex.I)

set_option maxHeartbeats 2500000 in
noncomputable def shortPrimeSum (n U : ℕ) (t : ℝ) : ℂ :=
  ∑ p ∈ PacketShortPrimeProgressions.smallPrimes n U,
    (Real.log (p:ℝ):ℂ) *
    ∑ a ∈ Ioc U (n/p), tail U a * phase (a*p) t

set_option maxHeartbeats 2500000 in
private theorem interval_translate {A : Type*} [AddCommMonoid A] (a b : ℕ) (f : ℕ → A) :
    (∑ k ∈ Ioc a b, f k) = ∑ j ∈ range (b-a), f (a+1+j) := by
  classical
  apply Finset.sum_nbij' (fun k => k-(a+1)) (fun j => a+1+j)
  · intro k hk
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hk
    exact mem_range.mpr (by omega)
  · intro j hj
    have h := mem_range.mp hj
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  · intro k hk
    have h := (mem_Ioc.mp hk).1
    omega
  · intro j _
    omega
  · intro k hk
    have h := (mem_Ioc.mp hk).1
    congr 1
    omega

/- The part with prime factor at most sqrt n is exactly a finite
mixture of geometric progressions of step at most U*sqrt n. -/
set_option maxHeartbeats 2500000 in
theorem shortPrimeSum_eq_progressions (n U : ℕ) (hU : 1 ≤ U) (t : ℝ) :
    shortPrimeSum n U t = ∑ s ∈ Finset.Icc 1 (U*n.sqrt),
      ∑ p ∈ PacketShortPrimeProgressions.primesAtStep n U s,
        PacketShortPrimeProgressions.coefficient s p *
        PacketDyadicKernel.progression s (PacketShortPrimeProgressions.firstIndex U s p)
          (PacketShortPrimeProgressions.length n U s p) t := by
  classical
  let F := fun s p =>
    PacketShortPrimeProgressions.coefficient s p *
      ∑ k ∈ Ioc (U/(s/p)) (n/s), phase (s*k) t
  have hp (p : ℕ) (hp : p ∈ PacketShortPrimeProgressions.smallPrimes n U) : 0 < p :=
    (mem_filter.mp hp).2.pos
  have hExpand :
      shortPrimeSum n U t =
        ∑ p ∈ PacketShortPrimeProgressions.smallPrimes n U,
          ∑ d ∈ Finset.Icc 1 U, F (d*p) p := by
    unfold shortPrimeSum
    apply sum_congr rfl
    intro p hp'
    rw [divisor_tail_reindex (n/p) U hU (fun a => phase (a*p) t),Finset.mul_sum]
    apply sum_congr rfl
    intro d _
    dsimp [F,PacketShortPrimeProgressions.coefficient]
    rw [Nat.mul_div_cancel d (hp p hp'),Nat.div_div_eq_div_mul,Nat.mul_comm p d]
    have hsum :
        (∑ k ∈ Ioc (U/d) (n/(d*p)), phase (d*k*p) t) =
          ∑ k ∈ Ioc (U/d) (n/(d*p)), phase (d*p*k) t := by
      apply sum_congr rfl
      intro k _
      have hs : d*k*p = d*p*k := by ac_rfl
      rw [hs]
    rw [hsum]
    ring
  rw [hExpand,PacketShortPrimeProgressions.step_reindex n U F]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro p _
  dsimp [F,PacketShortPrimeProgressions.firstIndex,PacketShortPrimeProgressions.length]
  congr 1
  rw [interval_translate]
  unfold PacketDyadicKernel.progression
  apply sum_congr rfl
  intro j _
  unfold phase
  congr 1
  push_cast
  ring


set_option maxHeartbeats 2500000 in
noncomputable def shortCoefficient (n U m : ℕ) : ℂ :=
  ∑ a ∈ m.divisors.filter (fun a => U < a ∧ m/a ∈ PacketShortPrimeProgressions.smallPrimes n U),
    tail U a * (Real.log ((m/a:ℕ):ℝ):ℂ)

/- The small-prime hyperbola agrees with the divisor coefficients in
the ordinary-length exponential sum. -/
set_option maxHeartbeats 2500000 in
theorem shortPrimeSum_eq_divisor_spectrum (n U : ℕ) (t : ℝ) :
    shortPrimeSum n U t =
      ∑ m ∈ Finset.Icc 1 n, shortCoefficient n U m * phase m t := by
  classical
  let primes := PacketShortPrimeProgressions.smallPrimes n U
  let F := fun m p =>
    if U < m/p ∧ p ∈ primes then tail U (m/p) * (Real.log (p:ℝ):ℂ) * phase m t else 0
  have hPrimes : (Finset.Icc 1 n).filter (fun p => p ∈ primes) = primes := by
    ext p
    simp only [mem_filter,Finset.mem_Icc,and_iff_right_iff_imp]
    intro hp
    have hi := mem_Ioc.mp (mem_filter.mp hp).1
    exact ⟨by have := hi.1; omega,hi.2.trans (Nat.sqrt_le_self n)⟩
  have hLeft : shortPrimeSum n U t =
      ∑ p ∈ Finset.Icc 1 n, ∑ a ∈ Finset.Icc 1 (n/p), F (p*a) p := by
    change (∑ p ∈ primes, (Real.log (p:ℝ):ℂ) * ∑ a ∈ Ioc U (n/p),
        tail U a * phase (a*p) t) = _
    rw [←hPrimes,sum_filter]
    apply sum_congr rfl
    intro p hp
    by_cases hP : p ∈ primes
    · rw [if_pos hP]
      have hp0 : 0 < p := (Finset.mem_Icc.mp hp).1
      have hA : (Finset.Icc 1 (n/p)).filter (fun a => U<a) = Ioc U (n/p) := by
        ext a
        simp only [mem_filter,Finset.mem_Icc,mem_Ioc]
        omega
      rw [Finset.mul_sum,←hA,sum_filter]
      apply sum_congr rfl
      intro a _
      dsimp [F]
      rw [Nat.mul_div_cancel_left _ hp0]
      by_cases ha : U<a
      · simp only [ha,hP,and_self,if_true]
        rw [Nat.mul_comm a p]
        ring
      · simp [ha]
    · simp [hP,F]
  rw [hLeft,← PacketShortPrimeProgressions.divisor_sum_eq_nested n F]
  apply sum_congr rfl
  intro m hm
  have hm0 : 0 < m := (Finset.mem_Icc.mp hm).1
  rw [← Nat.sum_div_divisors m (F m)]
  unfold shortCoefficient
  rw [Finset.sum_mul,sum_filter]
  apply sum_congr rfl
  intro a ha
  have hda := (Nat.mem_divisors.mp ha).1
  have ha0 : 0 < a := Nat.pos_of_dvd_of_pos hda hm0
  have hq0 := Nat.div_pos (Nat.le_of_dvd hm0 hda) ha0
  have hback : m/(m/a) = a := calc
    _ = (a*(m/a))/(m/a) := by rw [Nat.mul_div_cancel' hda]
    _ = _ := Nat.mul_div_cancel _ hq0
  simp only [F,hback,primes]

end PacketShortPrimeSpectrum
end

section

open Finset ArithmeticFunction

namespace PacketTypeIISplit

set_option maxHeartbeats 2500000 in
noncomputable def weightedCoefficient (U m : ℕ) (v : ℕ → ℝ) : ℂ :=
  ∑ a ∈ m.divisors.filter (fun a => U < a ∧ U < m/a),
    PacketShortPrimeSpectrum.tail U a * (v (m/a):ℂ)

set_option maxHeartbeats 2500000 in
noncomputable def shortWeight (n U k : ℕ) : ℝ :=
  if k ∈ PacketShortPrimeProgressions.smallPrimes n U then Real.log (k:ℝ) else 0

set_option maxHeartbeats 2500000 in
noncomputable def longWeight (n k : ℕ) : ℝ :=
  if k.Prime ∧ n.sqrt < k then Real.log (k:ℝ) else 0

set_option maxHeartbeats 2500000 in
noncomputable def powerWeight (k : ℕ) : ℝ :=
  if k.Prime then 0 else vonMangoldt k

set_option maxHeartbeats 2500000 in
private theorem split_weight {n U k : ℕ} (hk : U < k) :
    vonMangoldt k = shortWeight n U k + longWeight n k + powerWeight k := by
  by_cases hkP : k.Prime
  · by_cases hsmall : k ≤ n.sqrt
    · have hm : k ∈ PacketShortPrimeProgressions.smallPrimes n U :=
        mem_filter.mpr ⟨mem_Ioc.mpr ⟨hk,hsmall⟩,hkP⟩
      simp [shortWeight,longWeight,powerWeight,hm,hkP,not_lt.mpr hsmall,
        vonMangoldt_apply_prime hkP]
    · have hlarge := lt_of_not_ge hsmall
      have hm : k ∉ PacketShortPrimeProgressions.smallPrimes n U := by
        intro h
        exact hsmall ((mem_Ioc.mp (mem_filter.mp h).1).2)
      simp [shortWeight,longWeight,powerWeight,hm,hkP,hlarge,vonMangoldt_apply_prime hkP]
  · have hm : k ∉ PacketShortPrimeProgressions.smallPrimes n U :=
      fun h => hkP (mem_filter.mp h).2
    simp [shortWeight,longWeight,powerWeight,hm,hkP]

set_option maxHeartbeats 2500000 in
private theorem shortCoefficient_eq (n U m : ℕ) :
    PacketShortPrimeSpectrum.shortCoefficient n U m = weightedCoefficient U m (shortWeight n U) := by
  classical
  unfold PacketShortPrimeSpectrum.shortCoefficient weightedCoefficient
  rw [sum_filter,sum_filter]
  apply sum_congr rfl
  intro a _
  by_cases ha : U<a
  · by_cases hm : m/a ∈ PacketShortPrimeProgressions.smallPrimes n U
    · have hU := (mem_Ioc.mp (mem_filter.mp hm).1).1
      simp [shortWeight,ha,hm,hU]
    · simp [shortWeight,ha,hm]
  · simp [ha]

/- Exact Type II coefficient split by the prime-power status and size
of its von Mangoldt factor. -/
set_option maxHeartbeats 2500000 in
theorem split_coefficient (n U m : ℕ) :
    weightedCoefficient U m (fun k => vonMangoldt k) =
      PacketShortPrimeSpectrum.shortCoefficient n U m +
        weightedCoefficient U m (longWeight n) + weightedCoefficient U m powerWeight := by
  classical
  rw [shortCoefficient_eq]
  unfold weightedCoefficient
  simp only [←Finset.sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  have hU := (mem_filter.mp ha).2.2
  rw [split_weight (n := n) hU]
  push_cast
  ring

/- The prime above the square-root boundary is unique. -/
set_option maxHeartbeats 2500000 in
theorem unique_large_prime {n m p q : ℕ} (hm : m ≤ n) (hm0 : 0 < m)
    (hp : p.Prime) (hq : q.Prime) (hpL : n.sqrt < p) (hqL : n.sqrt < q)
    (hpm : p ∣ m) (hqm : q ∣ m) : p = q := by
  by_contra hne
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hne
  have hpq := hcop.mul_dvd_of_dvd_of_dvd hpm hqm
  have hUpper := (Nat.le_of_dvd hm0 hpq).trans hm
  have hLower : n < p*q := calc
    _ < (n.sqrt+1)*(n.sqrt+1) := Nat.lt_succ_sqrt n
    _ ≤ _ := Nat.mul_le_mul hpL hqL
  exact hLower.not_ge hUpper

end PacketTypeIISplit
end

section

open Finset

namespace PacketPowerSupport

/- A proper power above U has a square divisor whose root exceeds R
whenever R cubed is at most U. -/
set_option maxHeartbeats 2500000 in
theorem large_square_of_large_power {R U p k m : ℕ} (hRU : R^3 ≤ U) (hp : 0 < p)
    (hk : 2 ≤ k) (hU : U < p^k) (hm : p^k ∣ m) :
    ∃ r > R, r^2 ∣ m := by
  let r := p^(k/2)
  have hk2 : (k/2)*2 ≤ k := Nat.div_mul_le_self _ _
  have hk3 : k ≤ (k/2)*3 := by omega
  have hlarge : R < r := by
    by_contra! hr
    have hpow : p^k ≤ p^((k/2)*3) := Nat.pow_le_pow_right hp hk3
    have hpow' : r^3 ≤ R^3 := Nat.pow_le_pow_left hr _
    rw [pow_mul] at hpow
    exact (hU.not_ge) (hpow.trans (hpow'.trans hRU))
  refine ⟨r,hlarge,?_⟩
  change (p^(k/2))^2 ∣ m
  rw [←pow_mul]
  exact (pow_dvd_pow p hk2).trans hm

set_option maxHeartbeats 2500000 in
def squareMultiples (n r : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun m => r^2 ∣ m

set_option maxHeartbeats 2500000 in
def squareSupport (n R : ℕ) : Finset ℕ :=
  (Ioc R n).biUnion (squareMultiples n)

set_option maxHeartbeats 2500000 in
theorem mem_squareSupport_of_large_power {n R U p k m : ℕ}
    (hm0 : 0 < m) (hmN : m ≤ n) (hRU : R^3 ≤ U) (hp : 0 < p)
    (hk : 2 ≤ k) (hU : U < p^k) (hm : p^k ∣ m) :
    m ∈ squareSupport n R := by
  obtain ⟨r,hr,hrm⟩ := large_square_of_large_power hRU hp hk hU hm
  have hr0 : 0 < r := lt_of_le_of_lt (Nat.zero_le R) hr
  have hrN : r ≤ n := (by
    have := Nat.le_mul_of_pos_right r hr0
    simpa [pow_two] using this : r ≤ r^2).trans ((Nat.le_of_dvd hm0 hrm).trans hmN)
  unfold squareSupport
  exact mem_biUnion.mpr ⟨r,mem_Ioc.mpr ⟨hr,hrN⟩,mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm0,hmN⟩,hrm⟩⟩

set_option maxHeartbeats 2500000 in
private theorem card_squareMultiples (n : ℕ) {r : ℕ} (hr : 0 < r) :
    (squareMultiples n r).card ≤ n/(r^2) := by
  let f := fun m : ℕ => m/(r^2)
  have hr2 : 0 < r^2 := pow_pos hr _
  have hcard : (squareMultiples n r).card ≤ (Finset.Icc 1 (n/(r^2))).card := by
    apply card_le_card_of_injOn f
    · intro m hm
      obtain ⟨hmR,hdvd⟩ := mem_filter.mp hm
      have hs := Finset.mem_Icc.mp hmR
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hs.1 hdvd) hr2,Nat.div_le_div_right hs.2⟩
    · intro m hm m' hm' he
      have h := congrArg (· * r^2) he
      dsimp only [f] at h
      rw [Nat.div_mul_cancel (mem_filter.mp hm).2,Nat.div_mul_cancel (mem_filter.mp hm').2] at h
      exact h
  simpa [Nat.card_Icc] using hcard

/- A square divisor with large root places its multiples in a
set of size O(n log n / R). -/
set_option maxHeartbeats 2500000 in
theorem card_squareSupport_le {n R : ℕ} (hR : 0 < R) :
    (squareSupport n R).card ≤ ((n:ℝ)/(R:ℝ)) * (1+Real.log (n:ℝ)) := by
  classical
  have hR' : 0 < (R:ℝ) := by exact_mod_cast hR
  have hc := @Finset.card_biUnion_le _ _ _ (Ioc R n) (squareMultiples n)
  have hcR : ((squareSupport n R).card:ℝ) ≤ ∑ r ∈ Ioc R n,
      ((squareMultiples n r).card:ℝ) := by
    exact_mod_cast hc
  calc
    _ ≤ ∑ r ∈ Ioc R n, ((squareMultiples n r).card:ℝ) := hcR
    _ ≤ ∑ r ∈ Ioc R n, (n:ℝ)/((r:ℝ)^2) := by
      apply sum_le_sum
      intro r hr
      have hr0 : 0 < r := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hr).1
      have hcard := card_squareMultiples n hr0
      have hc : ((squareMultiples n r).card:ℝ) ≤ (n/(r^2):ℕ) := by exact_mod_cast hcard
      refine hc.trans ?_
      apply (le_div_iff₀ (by positivity : 0 < (r:ℝ)^2)).mpr
      exact_mod_cast Nat.div_mul_le_self n (r^2)
    _ ≤ ∑ r ∈ Ioc R n, ((n:ℝ)/(R:ℝ)) * (r:ℝ)⁻¹ := by
      apply sum_le_sum
      intro r hr
      have hrR : (R:ℝ) ≤ (r:ℝ) := by exact_mod_cast (mem_Ioc.mp hr).1.le
      have hr0 : 0 < (r:ℝ) := hR'.trans_le hrR
      calc
        _ = ((n:ℝ)/(r:ℝ))*(r:ℝ)⁻¹ := by field_simp <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (Nat.cast_nonneg n) hR' hrR) (by positivity)
    _ ≤ ∑ r ∈ Finset.Icc 1 n, ((n:ℝ)/(R:ℝ)) * (r:ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg
        (fun _ hr => Finset.mem_Icc.mpr ⟨(show 1 ≤ R from hR).trans (mem_Ioc.mp hr).1.le,(mem_Ioc.mp hr).2⟩)
        (fun _ _ _ => by positivity)
    _ = (n:ℝ)/(R:ℝ) * (harmonic n:ℝ) := by
      simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n) (by positivity)

end PacketPowerSupport
end

section

open Finset ArithmeticFunction
open scoped Moebius

namespace PacketTypeIIPower

set_option maxHeartbeats 2500000 in
private theorem powerWeight_nonneg (k : ℕ) : 0 ≤ PacketTypeIISplit.powerWeight k := by
  unfold PacketTypeIISplit.powerWeight
  split_ifs <;> simp [vonMangoldt_nonneg]

set_option maxHeartbeats 2500000 in
private theorem powerWeight_le (k : ℕ) : PacketTypeIISplit.powerWeight k ≤ vonMangoldt k := by
  unfold PacketTypeIISplit.powerWeight
  split_ifs <;> simp [vonMangoldt_nonneg]

set_option maxHeartbeats 2500000 in
private theorem proper_prime_power_of_nonzero {k : ℕ}
    (h : PacketTypeIISplit.powerWeight k ≠ 0) :
    ∃ p j : ℕ, p.Prime ∧ 2 ≤ j ∧ k = p^j := by
  have hnp : ¬ k.Prime := by
    intro hk
    exact h (by simp [PacketTypeIISplit.powerWeight,hk])
  have hk : vonMangoldt k ≠ 0 := by simpa [PacketTypeIISplit.powerWeight,hnp] using h
  obtain ⟨p,j,hp,hj,hpow⟩ := (isPrimePow_nat_iff k).mp (vonMangoldt_ne_zero_iff.mp hk)
  have hj2 : 2 ≤ j := by
    by_contra! hlt
    have hj1 : j=1 := by omega
    rw [hj1,pow_one] at hpow
    exact hnp (hpow ▸ hp)
  exact ⟨p,j,hp,hj2,hpow.symm⟩

set_option maxHeartbeats 2500000 in
theorem coefficient_zero_outside {n U R m : ℕ} (hm0 : 0 < m) (hmN : m ≤ n)
    (hRU : R^3 ≤ U) (hm : m ∉ PacketPowerSupport.squareSupport n R) :
    PacketTypeIISplit.weightedCoefficient U m PacketTypeIISplit.powerWeight = 0 := by
  classical
  unfold PacketTypeIISplit.weightedCoefficient
  apply sum_eq_zero
  intro a ha
  obtain ⟨hdiv,_,hU⟩ := mem_filter.mp ha
  have hdiva := (Nat.mem_divisors.mp hdiv).1
  by_cases hz : PacketTypeIISplit.powerWeight (m/a) = 0
  · simp [hz]
  · exfalso
    obtain ⟨p,j,hp,hj,hpow⟩ := proper_prime_power_of_nonzero hz
    have hdivPower : p^j ∣ m := by
      rw [←hpow]
      exact ⟨a,(Nat.div_mul_cancel hdiva).symm⟩
    exact hm (PacketPowerSupport.mem_squareSupport_of_large_power hm0 hmN hRU
      hp.pos hj (by simpa [hpow] using hU) hdivPower)

set_option maxHeartbeats 2500000 in
private theorem norm_tail_le_divisor_card (U a : ℕ) :
    ‖PacketShortPrimeSpectrum.tail U a‖ ≤ (a.divisors.card:ℝ) := by
  classical
  unfold PacketShortPrimeSpectrum.tail
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ a.divisors.filter (fun d => U < d), (1:ℝ) := by
      apply sum_le_sum
      intro d _
      rw [Complex.norm_intCast,← Int.cast_abs]
      exact_mod_cast abs_moebius_le_one (n := d)
    _ = ((a.divisors.filter (fun d => U < d)).card:ℝ) := by simp
    _ ≤ _ := by exact_mod_cast card_le_card (filter_subset _ _)

set_option maxHeartbeats 2500000 in
theorem norm_coefficient_le {U m : ℕ} (hm : 0 < m) :
    ‖PacketTypeIISplit.weightedCoefficient U m PacketTypeIISplit.powerWeight‖ ≤
      (m.divisors.card:ℝ) * Real.log (m:ℝ) := by
  classical
  unfold PacketTypeIISplit.weightedCoefficient
  refine (norm_sum_le _ _).trans ?_
  let A := m.divisors.filter (fun a => U < a ∧ U < m / a)
  calc
    _ ≤ ∑ a ∈ A, (m.divisors.card:ℝ) * vonMangoldt (m/a) := by
      apply sum_le_sum
      intro a ha
      have had := (Nat.mem_divisors.mp (mem_filter.mp ha).1).1
      have hc : (a.divisors.card:ℝ) ≤ (m.divisors.card:ℝ) := by
        exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hm.ne' had)
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (powerWeight_nonneg _)]
      exact mul_le_mul ((norm_tail_le_divisor_card U a).trans hc)
        (powerWeight_le _) (powerWeight_nonneg _) (Nat.cast_nonneg _)
    _ ≤ ∑ a ∈ m.divisors, (m.divisors.card:ℝ) * vonMangoldt (m/a) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun a _ _ =>
        mul_nonneg (Nat.cast_nonneg _) vonMangoldt_nonneg)
    _ = _ := by rw [← mul_sum,Nat.sum_div_divisors,vonMangoldt_sum]

/- A uniform divisor-count bound B gives a global square budget
for the coefficient error from the higher prime powers. -/
set_option maxHeartbeats 2500000 in
theorem coefficient_square_sum_le {n U R : ℕ} (hR : 0 < R) (hRU : R^3 ≤ U)
    (B : ℝ) (hB : 0 ≤ B)
    (hDiv : ∀ m ∈ Finset.Icc 1 n, (m.divisors.card:ℝ) ≤ B) :
    (∑ m ∈ Finset.Icc 1 n,
      ‖PacketTypeIISplit.weightedCoefficient U m PacketTypeIISplit.powerWeight‖^2)
      ≤ ((n:ℝ)/(R:ℝ)) * (1+Real.log (n:ℝ)) * (B*Real.log (n:ℝ))^2 := by
  classical
  let S := PacketPowerSupport.squareSupport n R
  let f := fun m => ‖PacketTypeIISplit.weightedCoefficient U m PacketTypeIISplit.powerWeight‖^2
  have hSub : S ⊆ Finset.Icc 1 n := by
    intro m hm
    obtain ⟨_,_,hm⟩ := mem_biUnion.mp hm
    exact (mem_filter.mp hm).1
  calc
    _ = ∑ m ∈ S, f m := (sum_subset hSub (fun m hm hn => by
      unfold f
      obtain ⟨hm0,hmN⟩ := Finset.mem_Icc.mp hm
      rw [coefficient_zero_outside hm0 hmN hRU hn,norm_zero]
      norm_num)).symm
    _ ≤ ∑ _m ∈ S, (B*Real.log (n:ℝ))^2 := by
      apply sum_le_sum
      intro m hm
      have hmI := hSub hm
      obtain ⟨hm0,hmN⟩ := Finset.mem_Icc.mp hmI
      apply pow_le_pow_left₀ (norm_nonneg _)
      exact (norm_coefficient_le hm0).trans (mul_le_mul (hDiv m hmI)
        (Real.log_le_log (by exact_mod_cast hm0) (by exact_mod_cast hmN))
        (Real.log_natCast_nonneg _) hB)
    _ = (S.card:ℝ) * (B*Real.log (n:ℝ))^2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (PacketPowerSupport.card_squareSupport_le hR) (sq_nonneg _)

end PacketTypeIIPower
end

section

open Finset MeasureTheory ArithmeticFunction GoldbachVaughan
open scoped Moebius

namespace PacketExteriorLongPrime

set_option maxHeartbeats 2500000 in
noncomputable def weightedReal (U m : ℕ) (v : ℕ → ℝ) : ℝ :=
  ∑ a ∈ m.divisors.filter (fun a => U < a ∧ U < m / a),
    (∑ d ∈ a.divisors.filter (fun d => U < d), (μ d : ℝ)) * v (m/a)

set_option maxHeartbeats 2500000 in
theorem cast_weightedReal (U m : ℕ) (v : ℕ → ℝ) :
    (weightedReal U m v : ℂ) = PacketTypeIISplit.weightedCoefficient U m v := by
  unfold weightedReal PacketTypeIISplit.weightedCoefficient PacketShortPrimeSpectrum.tail
  push_cast
  rfl

set_option maxHeartbeats 2500000 in
noncomputable def longPrimeSum (n : ℕ) (t : ℝ) : ℂ :=
  exponentialSum n (fun m => weightedReal (PacketMediumTypeIExterior.cutoff n) m
    (PacketTypeIISplit.longWeight n)) t

set_option maxHeartbeats 2500000 in
noncomputable def powerSum (n : ℕ) (t : ℝ) : ℂ :=
  exponentialSum n (fun m => weightedReal (PacketMediumTypeIExterior.cutoff n) m
    PacketTypeIISplit.powerWeight) t

set_option maxHeartbeats 2500000 in
private theorem range_eq_insert_Icc (n : ℕ) :
    range (n+1) = insert 0 (Finset.Icc 1 n) := by
  ext m
  simp only [mem_range,mem_insert,Finset.mem_Icc]
  omega

/- Exact Type II split at U = floor(n^(1/16)). The long sum uses only
prime factors p > sqrt n, while the other two terms contain the small
prime factors and the proper prime powers. -/
set_option maxHeartbeats 2500000 in
theorem exact_typeII_split (n : ℕ) (t : ℝ) :
    exponentialSum n (PacketMediumTypeIExterior.typeII n) t =
      PacketShortPrimeSpectrum.shortPrimeSum n (PacketMediumTypeIExterior.cutoff n) t +
        longPrimeSum n t + powerSum n t := by
  classical
  let U := PacketMediumTypeIExterior.cutoff n
  have hW (m : ℕ) : PacketMediumTypeIExterior.typeII n m = weightedReal U m vonMangoldt := rfl
  have hPhase (k : ℕ) :
      Complex.exp (((2*Real.pi*((k:ℝ)*t):ℝ):ℂ)*Complex.I) =
        PacketShortPrimeSpectrum.phase k t := by
    unfold PacketShortPrimeSpectrum.phase
    congr 1
    push_cast
    ring
  rw [PacketShortPrimeSpectrum.shortPrimeSum_eq_divisor_spectrum]
  have hshort :
      (∑ k ∈ range (n+1), PacketShortPrimeSpectrum.shortCoefficient n U k *
        PacketShortPrimeSpectrum.phase k t) =
      ∑ k ∈ Finset.Icc 1 n, PacketShortPrimeSpectrum.shortCoefficient n U k *
        PacketShortPrimeSpectrum.phase k t := by
    rw [range_eq_insert_Icc, sum_insert (show (0:ℕ) ∉ Finset.Icc 1 n by simp)]
    simp [PacketShortPrimeSpectrum.shortCoefficient]
  rw [←hshort]
  have hCoefficient (m : ℕ) :
      (PacketMediumTypeIExterior.typeII n m : ℂ) =
        PacketShortPrimeSpectrum.shortCoefficient n U m +
          (weightedReal U m (PacketTypeIISplit.longWeight n) : ℂ) +
          (weightedReal U m PacketTypeIISplit.powerWeight : ℂ) := by
    simpa only [hW, cast_weightedReal] using PacketTypeIISplit.split_coefficient n U m
  unfold longPrimeSum powerSum exponentialSum
  simp only [hCoefficient, hPhase, add_mul, sum_add_distrib] <;> rfl

set_option maxHeartbeats 2500000 in
theorem power_square_integral_le {n R : ℕ} (hR : 0 < R)
    (hRU : R^3 ≤ PacketMediumTypeIExterior.cutoff n) (B : ℝ) (hB : 0 ≤ B)
    (hDiv : ∀ m ∈ Finset.Icc 1 n, (m.divisors.card:ℝ) ≤ B) :
    (∫ t in (0:ℝ)..1, ‖powerSum n t‖^2)
      ≤ ((n:ℝ)/(R:ℝ)) * (1+Real.log (n:ℝ)) * (B*Real.log (n:ℝ))^2 := by
  classical
  let U := PacketMediumTypeIExterior.cutoff n
  have hp := frontierDeepParseval n
    (fun m => weightedReal U m PacketTypeIISplit.powerWeight)
  change (∫ t in (0:ℝ)..1, ‖powerSum n t‖^2) =
    ∑ m ∈ range (n+1), (weightedReal U m PacketTypeIISplit.powerWeight)^2 at hp
  rw [hp,range_eq_insert_Icc,sum_insert (show (0:ℕ) ∉ Finset.Icc 1 n by simp)]
  have hzero : weightedReal U 0 PacketTypeIISplit.powerWeight = 0 := by
    simp [weightedReal]
  rw [hzero,zero_pow (by norm_num : (2:ℕ) ≠ 0),zero_add]
  have hSq (m : ℕ) :
      (weightedReal U m PacketTypeIISplit.powerWeight)^2 =
      ‖PacketTypeIISplit.weightedCoefficient U m PacketTypeIISplit.powerWeight‖^2 := by
    rw [←cast_weightedReal,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  simp_rw [hSq]
  exact PacketTypeIIPower.coefficient_square_sum_le hR hRU B hB hDiv

end PacketExteriorLongPrime
end

section

open Finset Filter Topology DyadicMixedB4DivisorGrowth

namespace PacketDivisorEnvelope

/- The divisor growth envelope is adapted from the registered source.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/45b40f5be8a9fdd821a399336a52cc75343903fd/lean/Conjectures/Goldbach/B13BoundedStepProductSaving.lean#L2009-L2028
-/

set_option maxHeartbeats 2500000 in
theorem divisor_envelope (k : ℕ) (hk : 0 < k) : ∃ C : ℝ, 1 ≤ C ∧ ∀ n m : ℕ, m ≤ n →
    (m.divisors.card : ℝ) ≤ C * (n : ℝ) ^ (1 / (k : ℝ) : ℝ) := by
  obtain ⟨C, CLower, estimate⟩ := divisorPower k hk
  let p : ℝ := 1 / (k : ℝ)
  have CNonnegative : 0 ≤ C := zero_le_one.trans CLower
  refine ⟨C ^ p, Real.one_le_rpow CLower (by unfold p; positivity), fun n m upper => ?_⟩
  by_cases mPositive : 0 < m
  · have mReal : (m : ℝ) ≤ n := by exact_mod_cast upper
    have standard := (estimate m mPositive).trans (mul_le_mul_of_nonneg_left mReal CNonnegative)
    have powered := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg m.divisors.card) k) standard
      (show 0 ≤ p by dsimp [p]; positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m.divisors.card),
      Real.mul_rpow CNonnegative (Nat.cast_nonneg n)] at powered
    have kReal : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    have kp : (k : ℝ) * p = 1 := by unfold p; field_simp
    rw [kp, Real.rpow_one] at powered
    exact powered
  · have mZero : m = 0 := by omega
    subst m
    simp only [Nat.divisors_zero, Finset.card_empty, Nat.cast_zero]
    positivity

end PacketDivisorEnvelope

end

section

open Filter Finset MeasureTheory ArithmeticFunction GoldbachVaughan
open scoped Topology ArithmeticFunction Moebius

namespace PacketExteriorLowerExact

open PacketExteriorGrid PacketMediumTypeIExterior PacketExteriorLongPrime
open PacketShortPrimeSpectrum

noncomputable section

set_option maxHeartbeats 2500000 in
private theorem eventually_mul_log_le_power (K ε δ : ℝ) (hK : 0 ≤ K)
    (hε : 0 < ε) (hδ : 0 < δ) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, K * (1 + Real.log (n : ℝ))^d ≤ ε * (n : ℝ)^δ := by
  let c : ℝ := ε / ((K+1) * (2:ℝ)^d)
  have hc : 0 < c := by unfold c; positivity
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hPower := ((isLittleO_log_rpow_rpow_atTop (d:ℝ) hδ).comp_tendsto hNat).bound hc
  have hLog := (Real.tendsto_log_atTop.comp hNat).eventually_ge_atTop (1 : ℝ)
  filter_upwards [hLog, hPower] with n hn hpower
  have hn' : (1:ℝ) ≤ Real.log (n:ℝ) := hn
  have hp : Real.log (n : ℝ)^d ≤ c*(n : ℝ)^δ := by
    have hall : |Real.log (n : ℝ)^(d:ℝ)| ≤ c*(n : ℝ)^δ := by
      simpa only [Function.comp_apply, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) δ)] using hpower
    rw [Real.rpow_natCast] at hall
    exact (le_abs_self _).trans hall
  calc
    _ ≤ K * ((2:ℝ) * Real.log (n:ℝ))^d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (by linarith only [hn']) d) hK
    _ = K * (2:ℝ)^d * Real.log (n:ℝ)^d := by rw [mul_pow, mul_assoc]
    _ ≤ (K+1) * (2:ℝ)^d * Real.log (n:ℝ)^d :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith : K ≤ K+1) (by positivity)) (by positivity)
    _ ≤ (K+1) * (2:ℝ)^d * (c*(n:ℝ)^δ) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by
      dsimp only [c]
      field_simp [show K+1 ≠ 0 by positivity] <;> ring

set_option maxHeartbeats 2500000 in
private theorem eventually_small_energy (f : ℕ → ℝ) {K δ ε : ℝ} {d : ℕ}
    (hK : 0 ≤ K) (hδ : 0 < δ) (hε : 0 < ε)
    (hf : ∀ᶠ n : ℕ in atTop,
      f n ≤ K*(1+Real.log (n : ℝ))^d*(n : ℝ)^(1-δ)) :
    ∀ᶠ n : ℕ in atTop, f n ≤ ε * (n : ℝ)/(1+Real.log (n : ℝ))^2 := by
  filter_upwards [hf, eventually_mul_log_le_power K ε δ hK hε hδ (d+2),
    eventually_ge_atTop (1:ℕ)] with n hn hg hn1
  have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply (le_div_iff₀ (by positivity : 0 < (1+Real.log (n:ℝ))^2)).mpr
  calc
    _ ≤ (K*(1+Real.log (n:ℝ))^d*(n:ℝ)^(1-δ)) * (1+Real.log (n:ℝ))^2 :=
      mul_le_mul_of_nonneg_right hn (sq_nonneg _)
    _ = K*(1+Real.log (n:ℝ))^(d+2)*(n:ℝ)^(1-δ) := by rw [pow_add]; ring
    _ ≤ (ε*(n:ℝ)^δ)*(n:ℝ)^(1-δ) :=
      mul_le_mul_of_nonneg_right hg (Real.rpow_nonneg hnpos.le _)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hnpos, show δ+(1-δ)=1 by ring, Real.rpow_one]

set_option maxHeartbeats 2500000 in
private theorem short_step_scale {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ cutoff n ∧ ((cutoff n * n.sqrt : ℕ) : ℝ) ≤ (n : ℝ)^(9/16:ℝ) := by
  have hx : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : (0:ℝ) ≤ n := zero_le_one.trans hx
  refine ⟨Nat.le_floor (by simpa using Real.one_le_rpow hx (by norm_num : (0:ℝ)≤1/16)), ?_⟩
  have hc : (cutoff n : ℝ) ≤ (n:ℝ)^(1/16:ℝ) := Nat.floor_le (Real.rpow_nonneg hx0 _)
  have hs : (n.sqrt:ℝ) ≤ (n:ℝ)^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hx0]
    exact_mod_cast Nat.sqrt_le' n
  rw [Nat.cast_mul]
  calc
    _ ≤ (n:ℝ)^(1/16:ℝ)*(n:ℝ)^(1/2:ℝ) := mul_le_mul hc hs (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add (zero_lt_one.trans_le hx)]; norm_num

set_option maxHeartbeats 2500000 in
private theorem short_energy (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ R : Set ℝ, MeasurableSet R → R ⊆ (arcs n)ᶜ →
      (∀ t ∈ R, (packetLength n : ℝ)/2 < dyadicCosineSum (packetLength n) t) →
      (∫ t in (0:ℝ)..1, R.indicator (fun x =>
        ‖shortPrimeSum n (cutoff n) x‖^2) t) ≤ ε*(n:ℝ)/(1+Real.log (n:ℝ))^2 := by
  obtain ⟨K, hK, hE⟩ := PacketExteriorProfileApplication.eventually_masked_progression_energy_le
    (ι := ℕ) (by positivity : 0 ≤ 2*Real.exp (4*Real.pi*(13/20 : ℝ)))
    PacketMediumLowerPressure.resonantGrid_early_tail PacketMediumLowerPressure.resonantGrid_late_tail
  have hs := eventually_mul_log_le_power K ε PacketExteriorScalarProfile.saving hK.le hε
    (by norm_num [PacketExteriorScalarProfile.saving]) 9
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have h2 := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<7/16)).comp hNat).eventually_ge_atTop 2
  filter_upwards [hE, hs, h2, eventually_ge_atTop (1:ℕ)] with n he hs h2 hn
  intro R hR hSub hRes
  obtain ⟨hU, hD⟩ := short_step_scale hn
  let D := cutoff n * n.sqrt
  have h2D : 2*D ≤ n := by
    have hx : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hh : (2:ℝ)*(D:ℝ) ≤ n := calc
      _ ≤ (2:ℝ)*(n:ℝ)^(9/16:ℝ) := mul_le_mul_of_nonneg_left hD (by norm_num)
      _ ≤ (n:ℝ)^(7/16:ℝ)*(n:ℝ)^(9/16:ℝ) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by rw [← Real.rpow_add hx]; norm_num
    exact_mod_cast hh
  let L := 1+Real.log (n:ℝ)
  have hLog : 0 ≤ Real.log (n:ℝ) := Real.log_natCast_nonneg _
  have hW : Real.log (n:ℝ) ≤ L := by dsimp [L]; linarith
  have he' := he D (cap n)
    (PacketShortPrimeProgressions.primesAtStep n (cutoff n))
    (PacketShortPrimeProgressions.firstIndex (cutoff n))
    (PacketShortPrimeProgressions.length n (cutoff n))
    PacketShortPrimeProgressions.coefficient
    (Real.log (n:ℝ)) R hD h2D rfl hLog hR (fun _ ht => hSub ht) hRes
    (fun d _ p _ => PacketShortPrimeProgressions.length_le n _ d p)
    (fun d hd => PacketShortPrimeProgressions.coefficient_budget (Finset.mem_Icc.mp hd).1
      ((Finset.mem_Icc.mp hd).2.trans (show D ≤ n by omega)))
  dsimp only [D] at he'
  simp_rw [← shortPrimeSum_eq_progressions n (cutoff n) hU] at he'
  refine he'.trans ?_
  apply (le_div_iff₀ (by dsimp [L]; positivity : 0 < L^2)).mpr
  have hPow : (Real.log (n:ℝ))^2 ≤ L^2 := pow_le_pow_left₀ hLog hW 2
  have hnp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  calc
    _ ≤ (K*L^2*L^5*(n:ℝ)^(1-PacketExteriorScalarProfile.saving))*L^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow hK.le) (by positivity))
        (by positivity)) (sq_nonneg _)
    _ = (K*L^9)*(n:ℝ)^(1-PacketExteriorScalarProfile.saving) := by ring
    _ ≤ (ε*(n:ℝ)^PacketExteriorScalarProfile.saving)*(n:ℝ)^(1-PacketExteriorScalarProfile.saving) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add hnp, show
        PacketExteriorScalarProfile.saving + (1-PacketExteriorScalarProfile.saving) = 1 by ring,
        Real.rpow_one]

set_option maxHeartbeats 2500000 in
private theorem power_energy (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (∫ t in (0:ℝ)..1, ‖powerSum n t‖^2) ≤
      ε*(n:ℝ)/(1+Real.log (n:ℝ))^2 := by
  obtain ⟨C, hC, hEnv⟩ := PacketDivisorEnvelope.divisor_envelope 192 (by norm_num)
  refine eventually_small_energy _ (K := 2*C^2) (δ := 1/96) (d := 3)
    (by positivity) (by norm_num) hε ?_
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have h2 := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/48)).comp hNat).eventually_ge_atTop 2
  filter_upwards [h2, eventually_ge_atTop (1:ℕ)] with n h2 hn
  have hnp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let X := (n:ℝ)^(1/48:ℝ)
  let R : ℕ := ⌊X⌋₊
  let L := 1+Real.log (n:ℝ)
  let B := C*(n:ℝ)^(1/192:ℝ)
  have hXR : X/2 ≤ (R:ℝ) := by
    have hh := Nat.lt_floor_add_one X
    change X < (R:ℝ)+1 at hh
    have h2' : (2:ℝ) ≤ X := h2
    linarith only [hh, h2']
  have hX : 0 < X := by unfold X; positivity
  have hR : 0 < R := by
    exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < X/2) hXR)
  have hRU : R^3 ≤ cutoff n := by
    apply Nat.le_floor
    push_cast
    calc
      _ ≤ X^3 := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hX.le) _
      _ = _ := by
        dsimp only [X]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnp.le]
        norm_num
  have hB : 0 ≤ B := by unfold B; positivity
  have hbound (m : ℕ) (hm : m ∈ Finset.Icc 1 n) : (m.divisors.card:ℝ) ≤ B := by
    have hb := hEnv n m (Finset.mem_Icc.mp hm).2
    norm_num at hb
    exact hb
  have hNR : (n:ℝ)/(R:ℝ) ≤ 2*(n:ℝ)^(1-1/48:ℝ) := calc
    _ ≤ (n:ℝ)/(X/2) := div_le_div_of_nonneg_left hnp.le (by positivity) hXR
    _ = 2*((n:ℝ)/(n:ℝ)^(1/48:ℝ)) := by dsimp [X]; ring
    _ = _ := by rw [Real.rpow_sub hnp, Real.rpow_one]
  have hLog : 0 ≤ Real.log (n:ℝ) := Real.log_natCast_nonneg _
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hLogL : Real.log (n:ℝ) ≤ L := by dsimp [L]; linarith
  calc
    _ ≤ ((n:ℝ)/(R:ℝ))*L*(B*Real.log (n:ℝ))^2 :=
      power_square_integral_le hR hRU B hB hbound
    _ ≤ (2*(n:ℝ)^(1-1/48:ℝ))*L*(B*L)^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hNR hL)
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hLogL hB) _)
        (sq_nonneg _) (by positivity)
    _ = (2*C^2)*L^3*((n:ℝ)^(1-1/48:ℝ)*((n:ℝ)^(1/192:ℝ))^2) := by
      dsimp only [B]
      ring
    _ = _ := by
      rw [← Real.rpow_natCast ((n:ℝ)^(1/192:ℝ)) 2, ← Real.rpow_mul hnp.le, ← Real.rpow_add hnp]
      norm_num [L]

set_option maxHeartbeats 2500000 in
private theorem masked_eq_setIntegral {R : Set ℝ} (hR : MeasurableSet R) (f : ℝ → ℝ) :
    (∫ t in (0:ℝ)..1, R.indicator f t) = ∫ t in R ∩ Set.Ioc (0:ℝ) 1, f t := by
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator hR, Set.inter_comm]

set_option maxHeartbeats 2500000 in
private theorem square_integral_mono {R S : Set ℝ} (hRS : R ⊆ S)
    {F : ℝ → ℂ} (hF : Continuous F) :
    (∫ t in R ∩ Set.Ioc (0:ℝ) 1, ‖F t‖^2) ≤
      ∫ t in S ∩ Set.Ioc (0:ℝ) 1, ‖F t‖^2 := by
  exact setIntegral_mono_set ((hF.norm.pow 2).intervalIntegrable (0:ℝ) 1 |>.1.mono_set
    Set.inter_subset_right) (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall fun _ hx => ⟨hRS hx.1, hx.2⟩)

/- The short progression component, prime powers and the Type I terms have
arbitrarily small square error on the resonant exterior. -/
set_option maxHeartbeats 2500000 in
theorem long_prime_approximation (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ R : Set ℝ, MeasurableSet R → R ⊆ (arcs n)ᶜ →
      (∀ t ∈ R, (packetLength n : ℝ)/2 < dyadicCosineSum (packetLength n) t) →
      (∫ t in (0:ℝ)..1, R.indicator (fun x =>
        ‖exponentialSum n Λ x - longPrimeSum n x‖^2) t) ≤
          ε*(n:ℝ)/(1+Real.log (n:ℝ))^2 := by
  have hsmall : 0 < ε/9 := by positivity
  filter_upwards [remainder_eventually (ε/9) hsmall, short_energy (ε/9) hsmall,
    power_energy (ε/9) hsmall] with n hI hS hP
  intro R hR hSub hRes
  let a (t : ℝ) := exponentialSum n Λ t - exponentialSum n (typeII n) t
  let b := shortPrimeSum n (cutoff n)
  let c := powerSum n
  have ha : Continuous a := (exponentialSum_continuous ..).sub (exponentialSum_continuous ..)
  have hb : Continuous b := by
    change Continuous (fun t => shortPrimeSum n (cutoff n) t)
    unfold shortPrimeSum phase
    fun_prop
  have hc : Continuous c := exponentialSum_continuous ..
  have hIdentity : ∀ t : ℝ, exponentialSum n Λ t - longPrimeSum n t =
      a t + b t - (-c t) := by
    intro t
    dsimp only [a, b, c]
    rw [exact_typeII_split]
    abel
  rw [masked_eq_setIntegral hR]
  simp_rw [hIdentity]
  refine (restricted_energy_sub_three R a b (fun t => -c t) ha hb hc.neg).trans ?_
  simp only [norm_neg]
  have hRI := (square_integral_mono hSub ha).trans hI
  have hRS := hS R hR hSub hRes
  rw [masked_eq_setIntegral hR] at hRS
  have hRP : (∫ t in R ∩ Set.Ioc (0:ℝ) 1, ‖c t‖^2) ≤
      ε/9*(n:ℝ)/(1+Real.log (n:ℝ))^2 := by
    rw [intervalIntegral.integral_of_le zero_le_one] at hP
    have hRegion : R ∩ Set.Ioc (0:ℝ) 1 ≤ᵐ[volume] Set.Ioc (0:ℝ) 1 :=
      Eventually.of_forall (fun _ hx => hx.2)
    exact (setIntegral_mono_set (hc.norm.pow 2 |>.intervalIntegrable (0:ℝ) 1).1
      (Eventually.of_forall fun _ => sq_nonneg _) hRegion).trans hP
  calc
    _ ≤ 3*(ε/9*(n:ℝ)/(1+Real.log (n:ℝ))^2 + ε/9*(n:ℝ)/(1+Real.log (n:ℝ))^2 +
         ε/9*(n:ℝ)/(1+Real.log (n:ℝ))^2) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add hRI hRS) hRP) (by norm_num)
    _ = _ := by ring

end
end PacketExteriorLowerExact
end

section
open Filter Finset MeasureTheory
namespace PacketExteriorLowerExact
open PacketExteriorGrid
noncomputable section

set_option maxHeartbeats 2500000 in
def arcsAt (n b : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ b ∧ a ≤ q ∧ a.Coprime q ∧
    |t - (a:ℝ)/q| ≤ (b:ℝ)/((q:ℝ)*n)}

set_option maxHeartbeats 2500000 in
theorem arcsAt_measurable (n b : ℕ) : MeasurableSet (arcsAt n b) := by
  let Index := {i : ℕ × ℕ // 1 ≤ i.1 ∧ i.1 ≤ b ∧ i.2 ≤ i.1 ∧ i.2.Coprime i.1}
  have heq : arcsAt n b = ⋃ i : Index,
      {t : ℝ | |t-(i.val.2:ℝ)/(i.val.1:ℝ)| ≤ (b:ℝ)/((i.val.1:ℝ)*n)} := by
    ext t
    constructor
    · rintro ⟨q,a,hq,hb,ha,hc,ht⟩
      exact Set.mem_iUnion.mpr ⟨⟨(q,a),hq,hb,ha,hc⟩,ht⟩
    · intro ht
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ht
      exact ⟨i.val.1,i.val.2,i.property.1,i.property.2.1,i.property.2.2.1,
        i.property.2.2.2,hi⟩
  rw [heq]
  exact MeasurableSet.iUnion fun _ =>
    (isClosed_le (continuous_abs.comp (continuous_id.sub continuous_const))
      continuous_const).measurableSet


set_option maxHeartbeats 2500000 in
def gridCutoff (n : ℕ) : ℕ := Nat.log 2 (n+2)^2

set_option maxHeartbeats 2500000 in
def resonanceMask (n : ℕ) : Set ℝ :=
  {t : ℝ | t ∉ arcsAt n (gridCutoff n) ∧
    (1/2:ℝ) < dyadicCosineSum (packetLength n) t / (packetLength n : ℝ) ∧
    t ∉ arcsAt n ((gridCutoff n)^2)}


set_option maxHeartbeats 2500000 in
theorem resonanceMask_measurable (n : ℕ) : MeasurableSet (resonanceMask n) := by
  have hC : Continuous (fun t => dyadicCosineSum (packetLength n) t / (packetLength n : ℝ)) := by
    unfold dyadicCosineSum
    fun_prop
  exact (arcsAt_measurable n _).compl.inter
    ((isOpen_lt (continuous_const : Continuous (fun _ : ℝ => (1/2:ℝ))) hC).measurableSet.inter
      (arcsAt_measurable n _).compl)


end
end PacketExteriorLowerExact
end

open Filter Finset MeasureTheory
open scoped Topology
set_option maxHeartbeats 2500000 in
theorem Conjectures.Cuts.Task9d7ebeec1c1fcebc900d68f7 : (have x1 : ℕ → ℕ := fun (x1 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x1 / (2 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ); have x3 : ℕ → ℕ → Set ℝ := fun (x3 x4 : ℕ) => {x5 : ℝ | ∃ (x6 : ℕ) (x7 : ℕ), (1 : ℕ) ≤ x6 ∧ x6 ≤ x4 ∧ x7 ≤ x6 ∧ x7.Coprime x6 ∧ |x5 - (↑x7 : ℝ) / (↑x6 : ℝ)| ≤ (↑x4 : ℝ) / ((↑x6 : ℝ) * (↑x3 : ℝ))}; have x4 : ℕ → ℝ → Prop := fun (x4 : ℕ) (x5 : ℝ) => (1 / 2 : ℝ) < (∑ x6 ∈ Finset.range (x1 x4), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x6 + (1 : ℕ)) * x5)) / (↑(x1 x4) : ℝ); have x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (2 / 7 : ℝ)⌋₊; have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | x7 ∉ x3 x6 (x2 x6) ∧ x4 x6 x7 ∧ x7 ∉ x3 x6 (x2 x6 ^ (2 : ℕ))} \ x3 x6 (x5 x6); have x7 : ℕ → ℕ → ℝ := fun (x7 x8 : ℕ) =>   have x9 : ℕ := ⌊(↑x7 : ℝ) ^ (1 / 16 : ℝ)⌋₊;   ∑ x10 ∈ x8.divisors with x9 < x10 ∧ x9 < x8 / x10, (∑ x11 ∈ x10.divisors with x9 < x11, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x11) : ℝ)) * if Nat.Prime (x8 / x10) ∧ x7.sqrt < x8 / x10 then Real.log (↑(x8 / x10) : ℝ) else (0 : ℝ); have x8 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x8 : ℕ) (x9 : ℕ → ℝ) (x10 : ℝ) => ∑ x11 ∈ Finset.range (x8 + (1 : ℕ)), (↑(x9 x11) : ℂ) * Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑x11 : ℝ) * x10)) : ℂ) * Complex.I); ∃ (x9 : ℕ), ∀ x10 ≥ x9, ∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), (x6 x10).indicator (fun (x13 : ℝ) => ‖x8 x10 (⇑ArithmeticFunction.vonMangoldt : ℕ → ℝ) x13 - x8 x10 (x7 x10) x13‖ ^ (2 : ℕ)) x12 ≤ (↑x10 : ℝ) / ((25600000 : ℝ) * ((1 : ℝ) + Real.log (↑x10 : ℝ)) ^ (2 : ℕ))) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (PacketExteriorLowerExact.long_prime_approximation (1/25600000) (by norm_num))
  refine ⟨N, ?_⟩
  intro n hn
  dsimp only
  let P := PacketMediumTypeIExterior.cap n
  let R := PacketExteriorLowerExact.resonanceMask n \ PacketExteriorLowerExact.arcsAt n P
  have hR : MeasurableSet R :=
    (PacketExteriorLowerExact.resonanceMask_measurable n).diff
      (PacketExteriorLowerExact.arcsAt_measurable n P)
  have hSub : R ⊆ (PacketMediumTypeIExterior.arcs n)ᶜ := fun _ ht => ht.2
  have hL : 0 < (PacketExteriorGrid.packetLength n : ℝ) := by
    exact_mod_cast Nat.zero_lt_one.trans_le (le_max_left 1 (Nat.log 2 n / 2))
  have hRes : ∀ t ∈ R, (PacketExteriorGrid.packetLength n : ℝ)/2 <
      PacketExteriorGrid.dyadicCosineSum (PacketExteriorGrid.packetLength n) t := by
    intro t ht
    have h := (lt_div_iff₀ hL).mp ht.1.2.1
    linarith only [h]
  refine (hN n hn R hR hSub hRes).trans_eq ?_
  rw [div_mul_eq_div_div]
  ring
end

section
section

open Complex Filter Finset Goldbach GoldbachTwistedMellin OAI.Ostmann
open scoped Classical Topology

noncomputable section
namespace PacketWidePrimitiveDensity

set_option maxHeartbeats 2500000 in
abbrev CharacterTag (Q : ℕ) := Σ r : Fin Q, DirichletCharacter ℂ (r.val + 1)
set_option maxHeartbeats 2500000 in
abbrev ZeroTag (Q : ℕ) := Σ _ : CharacterTag Q, ℂ

set_option maxHeartbeats 2500000 in
def nonprincipalFamily (Q : ℕ) : Finset (CharacterTag Q) :=
  @Finset.filter (CharacterTag Q) (fun i => i.2.IsPrimitive ∧ i.2 ≠ 1)
    (fun _ => Classical.propDecidable _) univ

set_option maxHeartbeats 2500000 in
theorem mem_nonprincipalFamily {Q : ℕ} {i : CharacterTag Q} :
    i ∈ nonprincipalFamily Q ↔ i.2.IsPrimitive ∧ i.2 ≠ 1 := by
  simp [nonprincipalFamily]

set_option maxHeartbeats 2500000 in
def primitiveFamily (Q : ℕ) : Finset (CharacterTag Q) :=
  univ.filter (fun i => i.2.IsPrimitive)

set_option maxHeartbeats 2500000 in
def selectedNonprincipal (Q : ℕ) (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ) :
    Finset (ZeroTag Q) :=
  (nonprincipalFamily Q).sigma (fun i => F (i.1.val + 1) i.2)

set_option maxHeartbeats 2500000 in
def selected (Q : ℕ) (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ) :
    Finset (ZeroTag Q) :=
  (primitiveFamily Q).sigma (fun i => F (i.1.val + 1) i.2)

set_option maxHeartbeats 2500000 in
theorem mem_selected {Q : ℕ} {F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ}
    {i : ZeroTag Q} : i ∈ selected Q F ↔ i.1.2.IsPrimitive ∧ i.2 ∈ F _ i.1.2 := by
  simp [selected, primitiveFamily]

set_option maxHeartbeats 2500000 in
def order {Q : ℕ} (i : ZeroTag Q) : ℝ :=
  analyticOrderNatAt (regularizedL i.1.2) i.2

set_option maxHeartbeats 2500000 in
theorem selected_filter_re (Q : ℕ) (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ)
    (σ : ℝ) :
    (selected Q F).filter (fun i => σ ≤ i.2.re) =
      selected Q (fun r χ => (F r χ).filter (fun z => σ ≤ z.re)) := by
  ext i
  simp only [mem_filter, mem_selected, and_assoc]

set_option maxHeartbeats 2500000 in
private def familyCharacter {Q : ℕ} (i : ↥(nonprincipalFamily Q)) :
    PrimitiveComplexCharacter :=
  ⟨i.val.1.val + 1, Nat.succ_pos _, i.val.2,
    (mem_nonprincipalFamily.mp i.property).1, (mem_nonprincipalFamily.mp i.property).2⟩

set_option maxHeartbeats 2500000 in
private theorem familyCharacter_injective (Q : ℕ) :
    Function.Injective (familyCharacter (Q := Q)) := by
  intro i j h
  have hr : i.val.1 = j.val.1 :=
    Fin.ext (Nat.add_right_cancel (congrArg PrimitiveComplexCharacter.modulus h))
  have hchar := congrArg
    (fun χ : PrimitiveComplexCharacter => (⟨χ.modulus, χ.character⟩ :
      Σ r : ℕ, DirichletCharacter ℂ r)) h
  exact Subtype.ext (Sigma.ext hr (Sigma.mk.inj_iff.mp hchar).2)

/- Each analytic multiplicity index of a chosen zero yields a distinct Ostmann index.
The injection adapts `GoldbachScaledDensity.densityZeros_order_le_ostmann_count`
to an arbitrary finite selection. -/
set_option maxHeartbeats 2500000 in
theorem nonprincipal_order_le_ostmann {Q : ℕ} (i : ↥(nonprincipalFamily Q))
    {σ T : ℝ} (hσ : 0 < σ) (S : Finset ℂ)
    (hS : ∀ z ∈ S, σ ≤ z.re ∧ |z.im| ≤ T ∧ regularizedL i.val.2 z = 0) :
    (∑ z ∈ S, analyticOrderNatAt (regularizedL i.val.2) z) ≤
      (V1 (familyCharacter i)).count σ T := by
  let m := fun z : ℂ => analyticOrderNatAt (regularizedL i.val.2) z
  let F := S.attach.sigma (fun z => range (m z.val))
  let χ := familyCharacter i
  have hχ : i.val.2 ≠ 1 := (mem_nonprincipalFamily.mp i.property).2
  have hL : χ.L = i.val.2.LFunction := rfl
  have he : χ.L = regularizedL i.val.2 := by
    simpa only [regularizedL, ite_eq_right hχ] using hL
  let packed (p : ↥F) : V2o χ := by
    obtain ⟨hre, _, hzero⟩ := hS p.val.1.val p.val.1.property
    have hz' : i.val.2.LFunction p.val.1.val = 0 := by
      simpa only [regularizedL, ite_eq_right hχ] using hzero
    have hre' : p.val.1.val.re < 1 := lt_of_not_ge fun h =>
      i.val.2.LFunction_ne_zero_of_one_le_re (Or.inl hχ) h hz'
    refine ⟨⟨p.val.1.val, p.val.2⟩, ⟨hσ.trans_le hre, hre', by rw [hL, hz']⟩, ?_⟩
    rw [he]
    exact mem_range.mp (mem_sigma.mp p.property).2
  let index (p : ↥F) := (V37 χ).symm (packed p)
  have hIndex (p : ↥F) : (V1 χ).zeros (index p) = p.val.1.val := by
    change ((V37 χ) ((V37 χ).symm (packed p))).val.1 = _
    rw [Equiv.apply_symm_apply]
  have hInj : Function.Injective index := by
    intro p p' hp
    have hh := congrArg Subtype.val ((V37 χ).symm.injective hp : packed p = packed p')
    change (p.val.1.val, p.val.2) = (p'.val.1.val, p'.val.2) at hh
    apply Subtype.ext
    refine Sigma.ext (Subtype.ext (congrArg Prod.fst hh)) ?_
    exact heq_of_eq (congrArg Prod.snd hh)
  have hCard : F.card = ((Finset.univ : Finset ↥F).card) := by simp
  calc
    _ = F.card := by simp only [F, card_sigma, card_range, m, Finset.sum_attach]
    _ = (Finset.univ : Finset ↥F).card := hCard
    _ ≤ _ := by
      unfold ComplexZeroEnumeration.count
      apply card_le_card_of_injOn index
      · intro p _
        obtain ⟨hre, him, _⟩ := hS p.val.1.val p.val.1.property
        refine mem_filter.mpr ⟨(ComplexZeroEnumeration.V2r (V1 χ) T _).mpr ?_, ?_⟩
        · rwa [hIndex]
        · rwa [hIndex]
      · intro p _ p' _ h
        exact hInj h

/- The raw verified density bound on a finite selection of regularized zeros of
primitive nonprincipal characters, including analytic multiplicities. -/
set_option maxHeartbeats 2500000 in
theorem nonprincipal_count :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℕ), 1 ≤ Q → ∀ {σ T : ℝ}, 2 ≤ T →
      1/2 ≤ σ → σ ≤ 1 → ∀ (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ),
      (∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), r ≤ Q →
        χ.IsPrimitive → χ ≠ 1 → ∀ z ∈ F r χ,
        σ ≤ z.re ∧ |z.im| ≤ T ∧ regularizedL χ z = 0) →
      (∑ i ∈ selectedNonprincipal Q F, order i) ≤
        C * ((Q : ℝ)^2 * T)^(3*(1-σ)/(2-σ)) * (Real.log ((Q : ℝ)*T))^13 := by
  obtain ⟨C, hC, hCount⟩ := OAI.Ostmann.V1f0
  refine ⟨C, hC, ?_⟩
  intro Q hQ σ T hT hσ hσ1 F hF
  let g : (↥(nonprincipalFamily Q)) ↪ PrimitiveComplexCharacter :=
    ⟨familyCharacter, familyCharacter_injective Q⟩
  let K := (nonprincipalFamily Q).attach.map g
  have hK : ∀ χ ∈ K, χ.modulus ≤ Q := by
    intro χ hχ
    obtain ⟨i, _, rfl⟩ := mem_map.mp hχ
    exact i.val.1.isLt
  refine le_trans ?_ (hCount Q hQ T σ hT hσ hσ1 K hK)
  rw [selectedNonprincipal, Finset.sum_sigma, show K = (nonprincipalFamily Q).attach.map g from rfl,
    Finset.sum_map, ← Finset.sum_attach (s := nonprincipalFamily Q)]
  apply sum_le_sum
  intro i _
  obtain ⟨hprim, hne⟩ := mem_nonprincipalFamily.mp i.property
  have hh := nonprincipal_order_le_ostmann i (show 0 < σ by linarith only [hσ]) _
    (hF _ i.val.2 i.val.1.isLt hprim hne)
  change (∑ z ∈ F (i.val.1.val+1) i.val.2,
    (analyticOrderNatAt (regularizedL i.val.2) z : ℝ)) ≤
      ((V1 (familyCharacter i)).count σ T : ℝ)
  exact_mod_cast hh

set_option maxHeartbeats 2500000 in
theorem nonprincipal_count_affine :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Q : ℕ), 1 ≤ Q → ∀ {σ T : ℝ}, 2 ≤ T →
      1/2 ≤ σ → σ ≤ 1 → ∀ (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ),
      (∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), r ≤ Q →
        χ.IsPrimitive → χ ≠ 1 → ∀ z ∈ F r χ,
        σ ≤ z.re ∧ |z.im| ≤ T ∧ regularizedL χ z = 0) →
      (∑ i ∈ selectedNonprincipal Q F, order i) ≤
        C * ((Q : ℝ)^2 * (T + 1))^((12/5 + 1/1000)*(1-σ)) := by
  obtain ⟨C, hC, hCount⟩ := aY.gO.aRB
  refine ⟨C, hC, ?_⟩
  intro Q hQ σ T hT hσ hσ1 F hF
  let S := selectedNonprincipal Q F
  have hmem (i : ↥S) : i.val.1 ∈ nonprincipalFamily Q ∧ i.val.2 ∈ F _ i.val.1.2 :=
    mem_sigma.mp i.property
  let pack (i : ↥S) : PrimitiveComplexCharacter × ℂ :=
    (familyCharacter ⟨i.val.1, (hmem i).1⟩, i.val.2)
  have hinj : Function.Injective pack := by
    intro i j hij
    have hfirst := familyCharacter_injective Q (congrArg Prod.fst hij)
    exact Subtype.ext
      (Sigma.ext (congrArg Subtype.val hfirst) (heq_of_eq (congrArg Prod.snd hij)))
  let emb : ↥S ↪ PrimitiveComplexCharacter × ℂ := ⟨pack, hinj⟩
  let R := S.attach.map emb
  have hdata (i : ↥S) :
      σ ≤ i.val.2.re ∧ |i.val.2.im| ≤ T ∧ regularizedL i.val.1.2 i.val.2 = 0 := by
    obtain ⟨hp, hne⟩ := mem_nonprincipalFamily.mp (hmem i).1
    exact hF _ i.val.1.2 i.val.1.1.isLt hp hne _ (hmem i).2
  have hL (i : ↥S) : (pack i).1.L = regularizedL i.val.1.2 := by
    have hne := (mem_nonprincipalFamily.mp (hmem i).1).2
    change i.val.1.2.LFunction = regularizedL i.val.1.2
    rw [regularizedL, ite_eq_right hne]
  have huz (i : ↥S) : i.val.2.re ≤ 1 := by
    have hne := (mem_nonprincipalFamily.mp (hmem i).1).2
    have hz : i.val.1.2.LFunction i.val.2 = 0 := by
      simpa only [regularizedL, ite_eq_right hne] using (hdata i).2.2
    exact (lt_of_not_ge fun hr => i.val.1.2.LFunction_ne_zero_of_one_le_re (Or.inl hne) hr hz).le
  have hRmod : ∀ x ∈ R, x.1.modulus ≤ Q := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact i.val.1.1.isLt
  have hRim : ∀ x ∈ R, |x.2.im| ≤ T := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact (hdata i).2.1
  have hRre : ∀ x ∈ R, σ ≤ x.2.re ∧ x.2.re ≤ 1 := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact ⟨(hdata i).1, huz i⟩
  have hRzero : ∀ x ∈ R, x.1.L x.2 = 0 := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    change (pack i).1.L i.val.2 = 0
    rw [hL]
    exact (hdata i).2.2
  have hsum : (∑ i ∈ S, order i) = ∑ x ∈ R, d7.multiplicity x := by
    rw [show R = S.attach.map emb from rfl, Finset.sum_map, ← Finset.sum_attach (s := S)]
    apply Finset.sum_congr rfl
    intro i _
    change (analyticOrderNatAt (regularizedL i.val.1.2) i.val.2 : ℝ) =
      (analyticOrderNatAt (pack i).1.L i.val.2 : ℝ)
    rw [hL]
  have hExp : aY.gO.exponent σ ≤ (12/5 + 1/1000)*(1-σ) := by
    unfold aY.gO.exponent
    split_ifs with h
    · linarith only [h]
    · nlinarith only [hσ1]
  have hQreal : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hX : 1 ≤ (Q : ℝ)^2 * (T+1) := by
    have hQsq : 1 ≤ (Q : ℝ)^2 := by
      nlinarith only [hQreal, sq_nonneg ((Q : ℝ) - 1)]
    calc
      _ = 1 * (1 : ℝ) := by ring
      _ ≤ (Q : ℝ)^2 * (T+1) :=
        mul_le_mul hQsq (by linarith only [hT]) zero_le_one (sq_nonneg _)
  change (∑ i ∈ S, order i) ≤ _
  rw [hsum]
  exact (hCount Q hQ T (by linarith only [hT]) σ hσ hσ1 R hRmod hRim hRre hRzero).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX hExp)
      (zero_le_one.trans hC))

set_option maxHeartbeats 2500000 in
theorem nonprincipal_count_capped :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Q : ℕ), 1 ≤ Q → ∀ {σ T : ℝ}, 2 ≤ T →
      1/2 ≤ σ → σ ≤ 1 → ∀ (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ),
      (∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), r ≤ Q →
        χ.IsPrimitive → χ ≠ 1 → ∀ z ∈ F r χ,
        σ ≤ z.re ∧ |z.im| ≤ T ∧ regularizedL χ z = 0) →
      (∑ i ∈ selectedNonprincipal Q F, order i) ≤
        C * ((Q : ℝ)^2 * (T + 1))^(min 1 ((12/5 + 1/1000)*(1-σ))) *
          (1 + Real.log ((Q : ℝ)*T))^13 := by
  obtain ⟨C₁, hC₁, hFast⟩ := nonprincipal_count_affine
  obtain ⟨C₂, hC₂, hBase⟩ := nonprincipal_count
  refine ⟨C₁+C₂, by linarith only [hC₁,hC₂], ?_⟩
  intro Q hQ σ T hT hσ hσ1 F hF
  let X := (Q : ℝ)^2 * (T+1)
  let X₀ := (Q : ℝ)^2 * T
  let u := (12/5+1/1000 : ℝ)*(1-σ)
  let u₀ := 3*(1-σ)/(2-σ)
  let ℓ := Real.log ((Q : ℝ)*T)
  have hQreal : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hTpos : 1 ≤ T := by linarith only [hT]
  have hℓ : 0 ≤ ℓ := by
    apply Real.log_nonneg
    simpa only [one_mul] using
      mul_le_mul hQreal hTpos zero_le_one (Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)
  have hX₀ : 1 ≤ X₀ := by
    have hQsq : 1 ≤ (Q : ℝ)^2 := by nlinarith only [hQreal, sq_nonneg ((Q : ℝ)-1)]
    simpa only [one_mul] using mul_le_mul hQsq hTpos zero_le_one (sq_nonneg (Q : ℝ))
  have hXstep : X₀ ≤ X := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have hX : 1 ≤ X := hX₀.trans hXstep
  change _ ≤ (C₁+C₂) * X^(min 1 u) * (1+ℓ)^13
  by_cases hu : u ≤ 1
  · rw [min_eq_right hu]
    have hpow : 1 ≤ (1+ℓ)^13 := by
      exact one_le_pow₀ (by linarith only [hℓ])
    calc
      _ ≤ C₁ * X^u := hFast Q hQ hT hσ hσ1 F hF
      _ ≤ (C₁+C₂) * X^u := mul_le_mul_of_nonneg_right (by linarith only [hC₂])
        (Real.rpow_nonneg (zero_le_one.trans hX) _)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hpow
  · rw [min_eq_left (le_of_lt (lt_of_not_ge hu))]
    have hu₀nonneg : 0 ≤ u₀ :=
      div_nonneg (by linarith only [hσ1]) (by linarith only [hσ1])
    have hu₀le : u₀ ≤ 1 := by
      apply (div_le_iff₀ (by linarith only [hσ1] : 0 < (2:ℝ)-σ)).mpr
      linarith only [hσ]
    have hpow : X₀^u₀ ≤ X^(1:ℝ) :=
      (Real.rpow_le_rpow (zero_le_one.trans hX₀) hXstep hu₀nonneg).trans
        (Real.rpow_le_rpow_of_exponent_le hX hu₀le)
    calc
      _ ≤ C₂ * X₀^u₀ * ℓ^13 := hBase Q hQ hT hσ hσ1 F hF
      _ ≤ (C₁+C₂)*X^(1:ℝ)*(1+ℓ)^13 := by
        apply mul_le_mul
        · exact mul_le_mul (by linarith only [hC₁]) hpow
            (Real.rpow_nonneg (zero_le_one.trans hX₀) _) (by linarith only [hC₁,hC₂])
        · exact pow_le_pow_left₀ hℓ (by linarith) _
        · exact pow_nonneg hℓ _
        · exact mul_nonneg (by linarith only [hC₁,hC₂]) (Real.rpow_nonneg (zero_le_one.trans hX) _)

set_option maxHeartbeats 2500000 in
private theorem principal_zero_mem {z : ℂ}
    (hre : 0 < z.re) (hz : regularizedL (1 : DirichletCharacter ℂ 1) z = 0) :
    z ∈ Vx.V59 := by
  have h1 : z ≠ 1 := fun he =>
    regularizedL_ne_zero_at_one (1 : DirichletCharacter ℂ 1) (he ▸ hz)
  have hzeta : riemannZeta z = 0 := by
    rw [regularizedL, ite_eq_left rfl, DirichletCharacter.LFunctionTrivChar₁,
      Function.update_of_ne h1] at hz
    change (z-1)*(1:DirichletCharacter ℂ 1).LFunction z = 0 at hz
    rw [DirichletCharacter.LFunction_modOne_eq] at hz
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr h1)
  exact ⟨hre, lt_of_not_ge (fun h => riemannZeta_ne_zero_of_one_le_re h hzeta), hzeta⟩

set_option maxHeartbeats 2500000 in
private theorem principal_order_eq {z : ℂ} (h1 : z ≠ 1) :
    analyticOrderNatAt (regularizedL (1 : DirichletCharacter ℂ 1)) z =
      analyticOrderNatAt riemannZeta z := by
  have he : regularizedL (1 : DirichletCharacter ℂ 1) =ᶠ[𝓝 z]
      (fun s : ℂ => (s-1)*riemannZeta s) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (Set.mem_compl_singleton_iff.mpr h1)] with w hw
    rw [regularizedL, ite_eq_left rfl, DirichletCharacter.LFunctionTrivChar₁,
      Function.update_of_ne (Set.mem_compl_singleton_iff.mp hw)]
    change (w-1)*(1:DirichletCharacter ℂ 1).LFunction w = _
    rw [DirichletCharacter.LFunction_modOne_eq]
  have hAn : AnalyticAt ℂ (fun w : ℂ => w-1) z := analyticAt_id.sub analyticAt_const
  have hZ : AnalyticAt ℂ riemannZeta z := by
    rw [analyticAt_iff_eventually_differentiableAt]
    filter_upwards [isOpen_compl_singleton.mem_nhds (Set.mem_compl_singleton_iff.mpr h1)] with w hw
    exact differentiableAt_riemannZeta (Set.mem_compl_singleton_iff.mp hw)
  have hm := hAn.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr h1)
  unfold analyticOrderNatAt
  rw [analyticOrderAt_congr he, analyticOrderAt_fun_mul hAn hZ, hm, zero_add]

/- The multiplicity injection from
`GoldbachPrincipalDensity.regularized_principal_finite_count_three`. -/
set_option maxHeartbeats 2500000 in
private theorem principal_order_le_of_tag_count {σ T E : ℝ} (hσ : 0 < σ)
    (hCount : ∀ U : Finset Vx.V1o, (∀ t ∈ U, σ ≤ t.val.1.re) →
      (∀ t ∈ U, |t.val.1.im| ≤ T) → (U.card : ℝ) ≤ E)
    (S : Finset ℂ) (hS : ∀ z ∈ S, σ ≤ z.re ∧ |z.im| ≤ T ∧
      regularizedL (1 : DirichletCharacter ℂ 1) z = 0) :
    (∑ z ∈ S, (analyticOrderNatAt (regularizedL (1 : DirichletCharacter ℂ 1)) z : ℝ)) ≤ E := by
  let m (z : ℂ) := analyticOrderNatAt (regularizedL (1 : DirichletCharacter ℂ 1)) z
  let D := S.attach.sigma (fun z => range (m z.1))
  let f (t : D) : Vx.V1o := ⟨(t.1.1.1,t.1.2),
    principal_zero_mem (hσ.trans_le (hS t.1.1.1 t.1.1.2).1)
      (hS t.1.1.1 t.1.1.2).2.2, by
    have hm := mem_range.mp (mem_sigma.mp t.2).2
    rw [← principal_order_eq (fun h => regularizedL_ne_zero_at_one
      (1 : DirichletCharacter ℂ 1) (h ▸ (hS t.1.1.1 t.1.1.2).2.2))]
    exact hm⟩
  have hf : Function.Injective f := by
    intro s t he
    have hv := congrArg Subtype.val he
    have hz : s.1.1=t.1.1 := Subtype.ext (congrArg Prod.fst hv)
    have hn : s.1.2=t.1.2 := congrArg Prod.snd hv
    exact Subtype.ext (Sigma.ext hz (heq_of_eq hn))
  let U := D.attach.image f
  have hCount' := hCount U
    (fun t ht => by obtain ⟨s, _, rfl⟩ := mem_image.mp ht; exact (hS s.1.1.1 s.1.1.2).1)
    (fun t ht => by obtain ⟨s, _, rfl⟩ := mem_image.mp ht; exact (hS s.1.1.1 s.1.1.2).2.1)
  have hCard : (U.card : ℝ) = ∑ z ∈ S, (m z : ℝ) := by
    rw [show U = D.attach.image f from rfl, card_image_of_injective _ hf, card_attach, card_sigma]
    simp only [card_range, Nat.cast_sum]
    exact sum_attach S (fun z : ℂ => (m z : ℝ))
  rw [← hCard]
  exact hCount'

/- The finite regularized principal count from the certified zeta density theorem. -/
set_option maxHeartbeats 2500000 in
theorem principal_count :
    ∃ C : ℝ, 0 < C ∧ ∀ {σ T : ℝ}, 2 ≤ T → 1/2 ≤ σ → σ ≤ 1 →
      ∀ S : Finset ℂ, (∀ z ∈ S, σ ≤ z.re ∧ |z.im| ≤ T ∧
        regularizedL (1 : DirichletCharacter ℂ 1) z = 0) →
      (∑ z ∈ S, (analyticOrderNatAt (regularizedL (1 : DirichletCharacter ℂ 1)) z : ℝ)) ≤
        C * T^(3*(1-σ)) * (Real.log T)^13 := by
  obtain ⟨C, hC, hCount⟩ := GoldbachPrincipalDensityThree.principal_density_three
  refine ⟨C, hC, ?_⟩
  intro σ T hT hlo hhi S hS
  exact principal_order_le_of_tag_count (by linarith only [hlo]) (hCount T σ hT hlo hhi) S hS

/- The zeta count capped by the total multiplicity through the given height. -/
set_option maxHeartbeats 2500000 in
theorem principal_count_capped :
    ∃ C : ℝ, 0 < C ∧ ∀ {σ T : ℝ}, 2 ≤ T → 1/2 ≤ σ → σ ≤ 1 →
      ∀ S : Finset ℂ, (∀ z ∈ S, σ ≤ z.re ∧ |z.im| ≤ T ∧
        regularizedL (1 : DirichletCharacter ℂ 1) z = 0) →
      (∑ z ∈ S, (analyticOrderNatAt (regularizedL (1 : DirichletCharacter ℂ 1)) z : ℝ)) ≤
        C * T^(min 1 (3*(1-σ))) * (Real.log T)^13 := by
  obtain ⟨C, hC, hCount⟩ := principal_count
  let D : ℝ := (39/Real.log (14/13))*(Real.log 2)⁻¹^12
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨C+D, by positivity, ?_⟩
  intro σ T hT hσ hσ1 S hS
  have hT0 : 0 ≤ T := by linarith only [hT]
  have hLogT := Real.log_nonneg (show 1 ≤ T by linarith only [hT])
  by_cases h : 3*(1-σ) ≤ 1
  · rw [min_eq_right h]
    exact (hCount hT hσ hσ1 S hS).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hD.le) (Real.rpow_nonneg hT0 _)) (pow_nonneg hLogT _))
  · rw [min_eq_left (le_of_lt (lt_of_not_ge h)), Real.rpow_one]
    have hLinear : (∑ z ∈ S,
        (analyticOrderNatAt (regularizedL (1 : DirichletCharacter ℂ 1)) z : ℝ)) ≤
        (39/Real.log (14/13))*T*Real.log T := by
      apply principal_order_le_of_tag_count (by linarith only [hσ]) _ S hS
      intro U hU hUT
      exact Vam.Vdt T hT U (fun t ht => hσ.trans (hU t ht)) hUT
    have hLog := OAI.Ostmann.Vka (Real.log T)
      (Real.log_le_log (by norm_num : (0 : ℝ) < 2) hT)
    refine hLinear.trans ?_
    calc
      (39/Real.log (14/13))*T*Real.log T ≤
          (39/Real.log (14/13))*T*((Real.log 2)⁻¹^12*(Real.log T)^13) :=
        mul_le_mul_of_nonneg_left hLog (by positivity)
      _ = D*T*(Real.log T)^13 := by dsimp only [D]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hC.le) hT0) (pow_nonneg hLogT _)

end PacketWidePrimitiveDensity
end
end

section

open Complex Filter Finset Goldbach OAI.Ostmann
open scoped BigOperators Classical Topology

namespace PacketFixedWindowCount

noncomputable section

open PacketWidePrimitiveDensity (CharacterTag nonprincipalFamily mem_nonprincipalFamily
  selectedNonprincipal nonprincipal_count_capped principal_count_capped)

set_option maxHeartbeats 2500000 in
private theorem card_le_image_orders {ι : Type*} (S : Finset ι) (ρ : ι → ℂ) (L : ℂ → ℂ)
    (h : ∀ z : ℂ, (S.filter fun i => ρ i = z).card ≤ analyticOrderNatAt L z) :
    (S.card : ℝ) ≤ ∑ z ∈ S.image ρ, (analyticOrderNatAt L z : ℝ) := by
  rw [Finset.card_eq_sum_card_image ρ S, Nat.cast_sum]
  apply Finset.sum_le_sum
  intro z _
  exact_mod_cast h z

set_option maxHeartbeats 2500000 in
private def tagCharacter {Q : ℕ} (i : ↥(nonprincipalFamily Q)) :
    PrimitiveComplexCharacter :=
  ⟨i.val.1.val + 1, Nat.succ_pos _, i.val.2,
    (mem_nonprincipalFamily.mp i.property).1, (mem_nonprincipalFamily.mp i.property).2⟩

set_option maxHeartbeats 2500000 in
private theorem tagCharacter_injective (Q : ℕ) :
    Function.Injective (tagCharacter (Q := Q)) := by
  intro i j h
  have hr : i.val.1 = j.val.1 :=
    Fin.ext (Nat.add_right_cancel (congrArg PrimitiveComplexCharacter.modulus h))
  have hchar := congrArg
    (fun χ : PrimitiveComplexCharacter => (⟨χ.modulus, χ.character⟩ :
      Σ r : ℕ, DirichletCharacter ℂ r)) h
  exact Subtype.ext (Sigma.ext hr (Sigma.mk.inj_iff.mp hchar).2)

set_option maxHeartbeats 2500000 in
private def tagEmbedding (Q : ℕ) : ↥(nonprincipalFamily Q) ↪ PrimitiveComplexCharacter :=
  ⟨tagCharacter, tagCharacter_injective Q⟩

set_option maxHeartbeats 2500000 in
private theorem mem_tagged_chars {Q : ℕ} (χ : PrimitiveComplexCharacter)
    (hχ : χ.modulus ≤ Q) :
    χ ∈ (nonprincipalFamily Q).attach.map (tagEmbedding Q) := by
  obtain ⟨q, hq, ψ, hp, hnp⟩ := χ
  cases q with
  | zero => omega
  | succ r =>
    have hr : r < Q := hχ
    let a : CharacterTag Q := ⟨⟨r, hr⟩, ψ⟩
    have ha : a ∈ nonprincipalFamily Q := mem_nonprincipalFamily.mpr ⟨hp, hnp⟩
    exact Finset.mem_map.mpr ⟨⟨a, ha⟩, by simp, rfl⟩

set_option maxHeartbeats 2500000 in
private theorem primitive_L_eq_regularized (χ : PrimitiveComplexCharacter) :
    χ.L = @regularizedL χ.modulus ⟨χ.positive.ne'⟩ χ.character := by
  letI : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  have hL : χ.L = χ.character.LFunction := rfl
  simpa only [regularizedL, ite_eq_right χ.nontrivial] using hL

/- A finite selection of exact zero copies, counted with its original multiplicities. -/
set_option maxHeartbeats 2000000 in
theorem primitive_capped_count :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Q : ℕ), 1 ≤ Q → ∀ {σ T : ℝ}, 2 ≤ T →
      1 / 2 ≤ σ → σ ≤ 1 → ∀ (K : Finset PrimitiveComplexCharacter),
      (∀ χ ∈ K, χ.modulus ≤ Q) → ∀ (S : PrimitiveComplexCharacter → Finset ℕ),
      (∀ χ ∈ K, S χ ⊆ (V1 χ).V14 T) →
      (∀ χ ∈ K, ∀ i ∈ S χ, σ ≤ ((V1 χ).zeros i).re) →
      (∑ χ ∈ K, ((S χ).card : ℝ)) ≤
        C * ((Q : ℝ)^2 * (T + 1))^(min 1 ((12 / 5 + 1 / 1000) * (1 - σ))) *
          (1 + Real.log ((Q : ℝ) * T))^13 := by
  obtain ⟨C, hC, hCount⟩ := nonprincipal_count_capped
  refine ⟨C, hC, ?_⟩
  intro Q hQ σ T hT hσ hσ₁ K hK S hHeight hReal
  let KQ := (nonprincipalFamily Q).attach.map (tagEmbedding Q)
  have hKQ : K ⊆ KQ := fun χ hχ => mem_tagged_chars χ (hK χ hχ)
  let chosen (χ : PrimitiveComplexCharacter) : Finset ℕ := if χ ∈ K then S χ else ∅
  let roots (r : ℕ) (ψ : DirichletCharacter ℂ r) : Finset ℂ :=
    if h : 0 < r ∧ ψ.IsPrimitive ∧ ψ ≠ 1 then
      let χ : PrimitiveComplexCharacter := ⟨r, h.1, ψ, h.2.1, h.2.2⟩
      (chosen χ).image (V1 χ).zeros
    else ∅
  have hValid (r : ℕ) [NeZero r] (ψ : DirichletCharacter ℂ r) (_hr : r ≤ Q)
      (hp : ψ.IsPrimitive) (hnp : ψ ≠ 1) (z : ℂ) (hz : z ∈ roots r ψ) :
      σ ≤ z.re ∧ |z.im| ≤ T ∧ regularizedL ψ z = 0 := by
    let χ : PrimitiveComplexCharacter := ⟨r, NeZero.pos r, ψ, hp, hnp⟩
    have hroots : roots r ψ = (chosen χ).image (V1 χ).zeros :=
      dif_pos ⟨NeZero.pos r, hp, hnp⟩
    rw [hroots] at hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    have hχ : χ ∈ K := by
      by_contra h
      simp [chosen, h] at hi
    have hi' : i ∈ S χ := by simpa only [chosen, if_pos hχ] using hi
    have hL : χ.L = regularizedL ψ := primitive_L_eq_regularized χ
    refine ⟨hReal χ hχ i hi', ((V1 χ).V2r T i).mp (hHeight χ hχ hi'), ?_⟩
    rw [← hL]
    exact (V1 χ).actual_zero i
  have hSelected :
      (∑ i ∈ (nonprincipalFamily Q).attach, ∑ z ∈ roots (i.val.1.val + 1) i.val.2,
        (analyticOrderNatAt (regularizedL i.val.2) z : ℝ)) =
        ∑ j ∈ selectedNonprincipal Q roots, PacketWidePrimitiveDensity.order j := by
    rw [selectedNonprincipal, Finset.sum_sigma]
    exact Finset.sum_attach (nonprincipalFamily Q) (fun i =>
      ∑ z ∈ roots (i.1.val + 1) i.2, (analyticOrderNatAt (regularizedL i.2) z : ℝ))
  calc
    _ = ∑ χ ∈ K, ((chosen χ).card : ℝ) := by
      apply Finset.sum_congr rfl
      intro χ hχ
      simp only [chosen, if_pos hχ]
    _ ≤ ∑ χ ∈ KQ, ((chosen χ).card : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hKQ (fun _ _ _ => Nat.cast_nonneg _)
    _ = ∑ i ∈ (nonprincipalFamily Q).attach, ((chosen (tagCharacter i)).card : ℝ) := by
      simp only [KQ, Finset.sum_map, tagEmbedding, Function.Embedding.coeFn_mk]
    _ ≤ ∑ i ∈ (nonprincipalFamily Q).attach, ∑ z ∈ roots (i.val.1.val + 1) i.val.2,
        (analyticOrderNatAt (regularizedL i.val.2) z : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨hp, hnp⟩ := mem_nonprincipalFamily.mp i.property
      let χ := tagCharacter i
      have hroots : roots (i.val.1.val + 1) i.val.2 = (chosen χ).image (V1 χ).zeros :=
        dif_pos ⟨Nat.succ_pos _, hp, hnp⟩
      have hL : χ.L = regularizedL i.val.2 := primitive_L_eq_regularized χ
      rw [hroots, ← hL]
      exact card_le_image_orders (chosen χ) (V1 χ).zeros χ.L (V52 χ (chosen χ))
    _ = _ := hSelected
    _ ≤ _ := hCount Q hQ hT hσ hσ₁ roots hValid

set_option maxHeartbeats 2500000 in
private theorem zeta_order_eq_regularized {z : ℂ} (h1 : z ≠ 1) :
    analyticOrderNatAt (regularizedL (1 : DirichletCharacter ℂ 1)) z =
      analyticOrderNatAt riemannZeta z := by
  have he : regularizedL (1 : DirichletCharacter ℂ 1) =ᶠ[𝓝 z]
      (fun s : ℂ => (s - 1) * riemannZeta s) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (Set.mem_compl_singleton_iff.mpr h1)] with w hw
    rw [regularizedL, ite_eq_left rfl, DirichletCharacter.LFunctionTrivChar₁,
      Function.update_of_ne (Set.mem_compl_singleton_iff.mp hw)]
    change (w - 1) * (1 : DirichletCharacter ℂ 1).LFunction w = _
    rw [DirichletCharacter.LFunction_modOne_eq]
  have hAn : AnalyticAt ℂ (fun w : ℂ => w - 1) z := analyticAt_id.sub analyticAt_const
  have hZ : AnalyticAt ℂ riemannZeta z := by
    rw [analyticAt_iff_eventually_differentiableAt]
    filter_upwards [isOpen_compl_singleton.mem_nhds (Set.mem_compl_singleton_iff.mpr h1)] with w hw
    exact differentiableAt_riemannZeta (Set.mem_compl_singleton_iff.mp hw)
  have hm := hAn.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr h1)
  unfold analyticOrderNatAt
  rw [analyticOrderAt_congr he, analyticOrderAt_fun_mul hAn hZ, hm, zero_add]

set_option maxHeartbeats 2500000 in
private theorem regularized_zeta_zero {z : ℂ} (hz : z ∈ Vx.V59) :
    regularizedL (1 : DirichletCharacter ℂ 1) z = 0 := by
  have hne : z ≠ 1 := by
    intro e
    have hlt : z.re < 1 := hz.2.1
    rw [e, Complex.one_re] at hlt
    exact (lt_irrefl (1 : ℝ)) hlt
  rw [regularizedL, ite_eq_left rfl, DirichletCharacter.LFunctionTrivChar₁,
    Function.update_of_ne hne]
  change (z - 1) * (1 : DirichletCharacter ℂ 1).LFunction z = 0
  rw [DirichletCharacter.LFunction_modOne_eq, hz.2.2, mul_zero]

set_option maxHeartbeats 2000000 in
theorem zeta_capped_count :
    ∃ C : ℝ, 0 < C ∧ ∀ {σ T : ℝ}, 2 ≤ T → 1 / 2 ≤ σ → σ ≤ 1 →
      ∀ S : Finset Vx.V1o, S ⊆ Vx.V3b T →
      (∀ i ∈ S, σ ≤ i.val.1.re) →
      (S.card : ℝ) ≤ C * T^(min 1 (3 * (1 - σ))) * (Real.log T)^13 := by
  obtain ⟨C, hC, hCount⟩ := principal_count_capped
  refine ⟨C, hC, ?_⟩
  intro σ T hT hσ hσ₁ S hHeight hReal
  let ρ (i : Vx.V1o) := i.val.1
  let Z := S.image ρ
  have hValid (z : ℂ) (hz : z ∈ Z) :
      σ ≤ z.re ∧ |z.im| ≤ T ∧ regularizedL (1 : DirichletCharacter ℂ 1) z = 0 := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨hReal i hi, (Vx.V5l T i).mp (hHeight hi), regularized_zeta_zero i.property.1⟩
  calc
    _ ≤ ∑ z ∈ Z, (analyticOrderNatAt riemannZeta z : ℝ) :=
      card_le_image_orders S ρ riemannZeta (Vx.Vze S)
    _ = ∑ z ∈ Z, (analyticOrderNatAt (regularizedL (1 : DirichletCharacter ℂ 1)) z : ℝ) := by
      apply Finset.sum_congr rfl
      intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      have hne : ρ i ≠ 1 := by
        intro e
        have hi : (ρ i).re < 1 := i.property.1.2.1
        rw [e, Complex.one_re] at hi
        exact (lt_irrefl (1 : ℝ)) hi
      rw [zeta_order_eq_regularized hne]
    _ ≤ _ := hCount hT hσ hσ₁ Z hValid

/- Total zero-copy count for typed families, including the lower half of the strip. -/
set_option maxHeartbeats 2500000 in
theorem primitive_total_count
    (Q : ℕ) (hQ : 1 ≤ Q) (T : ℝ) (hT : 2 ≤ T)
    (K : Finset PrimitiveComplexCharacter) (hK : ∀ χ ∈ K, χ.modulus ≤ Q)
    (S : PrimitiveComplexCharacter → Finset ℕ) (hHeight : ∀ χ ∈ K, S χ ⊆ (V1 χ).V14 T) :
    (∑ χ ∈ K, ((S χ).card : ℝ)) ≤
      (64 / Real.log (14 / 13)) * (Q : ℝ)^2 * (T + 1) * Real.log ((Q : ℝ) * T) := by
  have hQ₁ : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hT₀ : 0 ≤ T := by linarith
  have hQT : 2 ≤ (Q : ℝ) * T := hT.trans (le_mul_of_one_le_left hT₀ hQ₁)
  have hQT₀ : 0 < (Q : ℝ) * T := by linarith
  have hlog : 0 ≤ Real.log ((Q : ℝ) * T) :=
    Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans hQT)
  have hlogDen : 0 < Real.log (14 / 13 : ℝ) := Real.log_pos (by norm_num)
  let budget := (64 / Real.log (14 / 13)) * (T + 1) * Real.log ((Q : ℝ) * T)
  have hBudget : 0 ≤ budget := by dsimp only [budget]; positivity
  have hEach (χ : PrimitiveComplexCharacter) (hχ : χ ∈ K) :
      ((S χ).card : ℝ) ≤ budget := by
    let Z := V1 χ
    have hMod : (χ.modulus : ℝ) ≤ Q := by exact_mod_cast hK χ hχ
    have hMod₀ : 0 < (χ.modulus : ℝ) := by exact_mod_cast χ.positive
    have hArg : (χ.modulus : ℝ) * (T + 2) ≤ 2 * ((Q : ℝ) * T) := by
      calc
        _ ≤ (Q : ℝ) * (2 * T) :=
          mul_le_mul hMod (by linarith) (by linarith) (Nat.cast_nonneg Q)
        _ = _ := by ring
    have hLog := Real.log_le_log (mul_pos hMod₀ (by linarith)) hArg
    rw [Real.log_mul (by norm_num) hQT₀.ne'] at hLog
    have hLog' : Real.log ((χ.modulus : ℝ) * (T + 2)) ≤ 2 * Real.log ((Q : ℝ) * T) := by
      linarith only [hLog, Real.log_le_log (by norm_num : (0 : ℝ) < 2) hQT]
    have hZero := Z.Vd8 (V52 χ) T hT₀
    rw [Z.Vgd] at hZero
    calc
      _ ≤ ((Z.V14 T).card : ℝ) := by exact_mod_cast Finset.card_le_card (hHeight χ hχ)
      _ ≤ _ := hZero
      _ ≤ (32 / Real.log (14 / 13)) * (T + 1) * (2 * Real.log ((Q : ℝ) * T)) :=
        mul_le_mul_of_nonneg_left hLog' (by positivity)
      _ = budget := by dsimp only [budget]; ring
  have hCard : (K.card : ℝ) ≤ (Q : ℝ)^2 := by exact_mod_cast V14i K Q hK
  calc
    _ ≤ ∑ _χ ∈ K, budget := Finset.sum_le_sum hEach
    _ = (K.card : ℝ) * budget := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Q : ℝ)^2 * budget := mul_le_mul_of_nonneg_right hCard hBudget
    _ = _ := by dsimp only [budget]; ring

set_option maxHeartbeats 2500000 in
theorem zeta_total_count (T : ℝ) (hT : 2 ≤ T) (S : Finset Vx.V1o)
    (hHeight : S ⊆ Vx.V3b T) :
    (S.card : ℝ) ≤ 10 * T * Real.log T := by
  obtain ⟨Z, hZ, hError⟩ :=
    Conjectures.Goldbach.GmDirichletZeroCountAux.ZetaCaseQ1.zeta_zero_count hT
  let ρ (i : Vx.V1o) := i.val.1
  have hSub : S.image ρ ⊆ Z := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    exact (hZ _).mpr ⟨i.property.1.1, i.property.1.2.1,
      (Vx.V5l T i).mp (hHeight hi), i.property.1.2.2⟩
  have hSum :
      (∑ z ∈ S.image ρ, (analyticOrderNatAt riemannZeta z : ℝ)) ≤
        ((∑ z ∈ Z, analyticOrderNatAt riemannZeta z : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => Nat.cast_nonneg _)
  have hCard := (card_le_image_orders S ρ riemannZeta (Vx.Vze S)).trans hSum
  have hT₀ : 0 < T := by linarith
  have hπ : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have he : (1 : ℝ) ≤ Real.exp 1 := by
    simpa only [Real.exp_zero] using
      (Real.exp_le_exp.mpr (show (0 : ℝ) ≤ 1 by norm_num))
  have hProd := mul_le_mul hπ he (by norm_num : (0 : ℝ) ≤ 1) Real.pi_pos.le
  have hden : (1 : ℝ) ≤ 2 * Real.pi * Real.exp 1 := by linarith only [hProd]
  have hMain :
      (T / Real.pi) * Real.log (T / (2 * Real.pi * Real.exp 1)) ≤ T * Real.log T := by
    calc
      _ ≤ (T / Real.pi) * Real.log T :=
        mul_le_mul_of_nonneg_left
          (Real.log_le_log (by positivity) (div_le_self hT₀.le hden)) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_self hT₀.le hπ)
        (Real.log_nonneg (by linarith))
  have hLogHalf : (1 / 2 : ℝ) ≤ Real.log T := by
    have h := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)
    norm_num at h
    exact h.trans (Real.log_le_log (by norm_num) hT)
  have hLog₀ : 0 ≤ Real.log T := by linarith only [hLogHalf]
  have hTlog : (1 : ℝ) ≤ T * Real.log T := by
    simpa only [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num] using
      mul_le_mul hT hLogHalf (by norm_num : (0 : ℝ) ≤ 1 / 2) hT₀.le
  have hRem : 0.35 * Real.log T ≤ T * Real.log T :=
    mul_le_mul_of_nonneg_right (by linarith) hLog₀
  linarith only [hCard, hMain, (abs_le.mp hError).2, hTlog, hRem]

/- The lower-half contribution already saves a power before the ordinate cutoff. -/
set_option maxHeartbeats 2500000 in
theorem primitive_lower_half_weight
    (Q : ℕ) (hQ : 1 ≤ Q) (T X : ℝ) (hT : 2 ≤ T) (hX : 1 ≤ X)
    (K : Finset PrimitiveComplexCharacter) (hK : ∀ χ ∈ K, χ.modulus ≤ Q)
    (S : PrimitiveComplexCharacter → Finset ℕ) (hHeight : ∀ χ ∈ K, S χ ⊆ (V1 χ).V14 T)
    (hLower : ∀ χ ∈ K, ∀ i ∈ S χ, ((V1 χ).zeros i).re ≤ 1 / 2) :
    (∑ χ ∈ K, ∑ i ∈ S χ, X ^ (2 * ((V1 χ).zeros i).re - 2)) ≤
      ((64 / Real.log (14 / 13)) * (Q : ℝ)^2 * (T + 1) * Real.log ((Q : ℝ) * T)) / X := by
  have hX₀ : 0 ≤ X := zero_le_one.trans hX
  calc
    _ ≤ ∑ χ ∈ K, ((S χ).card : ℝ) * X⁻¹ := by
      apply Finset.sum_le_sum
      intro χ hχ
      calc
        _ ≤ ∑ _i ∈ S χ, X⁻¹ := by
          apply Finset.sum_le_sum
          intro i hi
          rw [← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le hX (by linarith only [hLower χ hχ i hi])
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (∑ χ ∈ K, ((S χ).card : ℝ)) * X⁻¹ := by rw [Finset.sum_mul]
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (primitive_total_count Q hQ T hT K hK S hHeight)
        (inv_nonneg.mpr hX₀)

set_option maxHeartbeats 2500000 in
theorem zeta_lower_half_weight
    (T X : ℝ) (hT : 2 ≤ T) (hX : 1 ≤ X)
    (S : Finset Vx.V1o) (hHeight : S ⊆ Vx.V3b T)
    (hLower : ∀ i ∈ S, i.val.1.re ≤ 1 / 2) :
    (∑ i ∈ S, X ^ (2 * i.val.1.re - 2)) ≤ (10 * T * Real.log T) / X := by
  have hX₀ : 0 ≤ X := zero_le_one.trans hX
  calc
    _ ≤ ∑ _i ∈ S, X⁻¹ := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hX (by linarith only [hLower i hi])
    _ = (S.card : ℝ) * X⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (zeta_total_count T hT S hHeight) (inv_nonneg.mpr hX₀)

end

end PacketFixedWindowCount

end
end

section
section

namespace PacketFixedWindowCount

noncomputable section

set_option maxHeartbeats 2500000 in
private theorem capped_base_at_double_le (Q T e : ℝ) (hQ : 1 ≤ Q) (hT : 1 ≤ T)
    (he : 0 ≤ e) :
    (Q^2 * (2 * T + 1))^(min 1 e) ≤ 3 * (Q^2 * T)^e := by
  have hQ₂ : (1 : ℝ) ≤ Q^2 := by
    simpa only [one_pow] using (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hQ 2)
  have hB : 1 ≤ Q^2 * T := by
    simpa only [mul_one] using mul_le_mul hQ₂ hT zero_le_one (sq_nonneg Q)
  have hA₀ : 0 ≤ Q^2 * (2 * T + 1) := mul_nonneg (sq_nonneg Q) (by linarith)
  have hA : Q^2 * (2 * T + 1) ≤ 3 * (Q^2 * T) := by
    calc
      _ ≤ Q^2 * (3 * T) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg Q)
      _ = _ := by ring
  let d : ℝ := min 1 e
  have hd₀ : 0 ≤ d := le_min zero_le_one he
  have hd₁ : d ≤ 1 := min_le_left _ _
  have hde : d ≤ e := min_le_right _ _
  calc
    _ ≤ (3 * (Q^2 * T))^d := Real.rpow_le_rpow hA₀ hA hd₀
    _ = (3 : ℝ)^d * (Q^2 * T)^d :=
      Real.mul_rpow (by norm_num) (zero_le_one.trans hB)
    _ ≤ (3 : ℝ)^(1 : ℝ) * (Q^2 * T)^e :=
      mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) hd₁)
        (Real.rpow_le_rpow_of_exponent_le hB hde) (Real.rpow_nonneg (zero_le_one.trans hB) _)
        (Real.rpow_nonneg (by norm_num) _)
    _ = _ := by rw [Real.rpow_one]

set_option maxHeartbeats 2500000 in
theorem primitive_capped_dyadic_le (Q T n C c b : ℝ) (hQ : 1 ≤ Q) (hT : 1 ≤ T)
    (hC : 0 ≤ C) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hLog : 1 + Real.log (Q * (2 * T)) ≤ 7 * (1 + Real.log n)) :
    C * (Q^2 * (2 * T + 1))^(min 1 (c * b)) * (1 + Real.log (Q * (2 * T)))^13 ≤
      C * 3 * 7^13 * (1 + Real.log n)^13 * (Q^2 * T)^(c * b) := by
  have hBase0 : (1 : ℝ) ≤ Q * (2 * T) := by
    simpa only [mul_one] using
      mul_le_mul hQ (show (1 : ℝ) ≤ 2 * T by linarith) zero_le_one (zero_le_one.trans hQ)
  have hLog0 := Real.log_nonneg hBase0
  have hScale0 : 0 ≤ 1 + Real.log (Q * (2 * T)) := add_nonneg zero_le_one hLog0
  have hBase := capped_base_at_double_le Q T (c * b) hQ hT (mul_nonneg hc hb)
  have hBound := pow_le_pow_left₀ hScale0 hLog 13
  calc
    _ ≤ (C * (3 * (Q^2 * T)^(c * b))) * (7 * (1 + Real.log n))^13 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hBase hC) hBound (pow_nonneg hScale0 _)
        (mul_nonneg hC (mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _)))
    _ = _ := by rw [mul_pow]; ring

set_option maxHeartbeats 2500000 in
theorem zeta_capped_dyadic_le (T n C b : ℝ) (hT : 1 ≤ T) (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hLog : 1 + Real.log (2 * T) ≤ 7 * (1 + Real.log n)) :
    C * (2 * T)^(min 1 (3 * b)) * (Real.log (2 * T))^13 ≤
      C * 3 * 7^13 * (1 + Real.log n)^13 * T^(3 * b) := by
  have hLog0 : 0 ≤ Real.log (2 * T) := Real.log_nonneg (by linarith)
  have hExp : 0 ≤ min (1 : ℝ) (3 * b) := le_min zero_le_one (by positivity)
  have hBase : (2 * T)^(min 1 (3 * b)) ≤ (2 * T + 1)^(min 1 (3 * b)) :=
    Real.rpow_le_rpow (by linarith) (by linarith) hExp
  have hPow : (Real.log (2 * T))^13 ≤ (1 + Real.log (2 * T))^13 :=
    pow_le_pow_left₀ hLog0 (by linarith) 13
  have hn := primitive_capped_dyadic_le 1 T n C 3 b le_rfl hT hC
    (by norm_num) hb (by simpa only [one_mul] using hLog)
  calc
    _ ≤ C * (2 * T + 1)^(min 1 (3 * b)) * (1 + Real.log (2 * T))^13 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hBase hC) hPow (pow_nonneg hLog0 _) (by positivity)
    _ ≤ _ := by simpa only [one_pow, one_mul] using hn

set_option maxHeartbeats 2500000 in
theorem primitive_total_dyadic_le (Q T n A : ℝ) (hQ : 1 ≤ Q) (hT : 1 ≤ T) (hA : 0 ≤ A)
    (hLog : 1 + Real.log (Q * (2 * T)) ≤ 7 * (1 + Real.log n)) :
    A * Q^2 * (2 * T + 1) * Real.log (Q * (2 * T)) ≤
      (21 * A) * (1 + Real.log n) * (Q^2 * T) := by
  have hBase0 : (1 : ℝ) ≤ Q * (2 * T) := by
    simpa only [mul_one] using
      mul_le_mul hQ (show (1 : ℝ) ≤ 2 * T by linarith) zero_le_one (zero_le_one.trans hQ)
  have hLog0 := Real.log_nonneg hBase0
  have hLog' : Real.log (Q * (2 * T)) ≤ 7 * (1 + Real.log n) := by linarith
  have hCoeff : A * Q^2 * (2 * T + 1) ≤ A * Q^2 * (3 * T) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hA (sq_nonneg Q))
  calc
    _ ≤ (A * Q^2 * (3 * T)) * (7 * (1 + Real.log n)) :=
      mul_le_mul hCoeff hLog' hLog0 (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 2500000 in
theorem zeta_total_dyadic_le (T n A : ℝ) (hT : 1 ≤ T) (hA : 0 ≤ A)
    (hLog : 1 + Real.log (2 * T) ≤ 7 * (1 + Real.log n)) :
    A * (2 * T) * Real.log (2 * T) ≤ (14 * A) * (1 + Real.log n) * T := by
  have hLog' : Real.log (2 * T) ≤ 7 * (1 + Real.log n) := by linarith
  calc
    _ ≤ (A * (2 * T)) * (7 * (1 + Real.log n)) :=
      mul_le_mul_of_nonneg_left hLog' (by positivity)
    _ = _ := by ring

end

end PacketFixedWindowCount

end
end

section
open Finset
open scoped BigOperators Classical

namespace PacketFixedWindow

noncomputable section

set_option maxHeartbeats 2500000 in
private def zeroCountMainTerm (q : ℕ) (t : ℝ) : ℝ :=
  (t / Real.pi) * Real.log ((q : ℝ) * t / (2 * Real.pi * Real.exp 1))

set_option maxHeartbeats 2500000 in
private def zeroCountError (q : ℕ) (t : ℝ) : ℝ :=
  0.35 * Real.log ((q : ℝ) * t) + 6.5

set_option maxHeartbeats 2500000 in
private theorem zero_count_main_log_le (q : ℕ) (hq : 1 ≤ q) (t : ℝ) (ht : 0 < t) :
    Real.log ((q : ℝ) * t / (2 * Real.pi * Real.exp 1)) ≤ Real.log ((q : ℝ) * t) := by
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hπ : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have he : (1 : ℝ) ≤ Real.exp 1 := by
    simpa only [Real.exp_zero] using
      (Real.exp_le_exp.mpr (show (0 : ℝ) ≤ 1 by norm_num))
  have hProd := mul_le_mul hπ he (by norm_num : (0 : ℝ) ≤ 1) Real.pi_pos.le
  have hden : (1 : ℝ) ≤ 2 * Real.pi * Real.exp 1 := by
    linarith only [hProd]
  exact Real.log_le_log (by positivity) (div_le_self (by positivity) hden)

set_option maxHeartbeats 2500000 in
private theorem zero_count_main_le (q : ℕ) (hq : 1 ≤ q) (t : ℝ) (ht : 2 ≤ t) :
    zeroCountMainTerm q t ≤ t * Real.log ((q : ℝ) * t) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have ht0 : 0 < t := by linarith
  have hπ : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hbase : (1 : ℝ) ≤ (q : ℝ) * t := by
    simpa only [mul_one] using
      (mul_le_mul hq1 (show (1 : ℝ) ≤ t by linarith) zero_le_one
        (Nat.cast_nonneg (α := ℝ) q))
  unfold zeroCountMainTerm
  calc
    _ ≤ (t / Real.pi) * Real.log ((q : ℝ) * t) :=
      mul_le_mul_of_nonneg_left (zero_count_main_log_le q hq t ht0) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_self ht0.le hπ) (Real.log_nonneg hbase)

set_option maxHeartbeats 2500000 in
private theorem zero_count_main_sub_le (q : ℕ) (hq : 1 ≤ q) (L H : ℝ)
    (hL : 2 ≤ L) (hLH : L ≤ H) (hWidth : H - L ≤ 2) :
    zeroCountMainTerm q H - zeroCountMainTerm q L ≤
      2 * (1 + Real.log ((q : ℝ) * H)) := by
  let K : ℝ := 2 * Real.pi * Real.exp 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hL0 : 0 < L := by linarith
  have hH0 : 0 < H := hL0.trans_le hLH
  have hπ : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hbase : (1 : ℝ) ≤ (q : ℝ) * H := by
    simpa only [mul_one] using
      (mul_le_mul hq1 (show (1 : ℝ) ≤ H by linarith) zero_le_one
        (Nat.cast_nonneg (α := ℝ) q))
  have hArg : (q : ℝ) * H / K = ((q : ℝ) * L / K) * (H / L) := by
    field_simp [hL0.ne', hK.ne'] <;> ring
  have hLog : Real.log ((q : ℝ) * H / K) =
      Real.log ((q : ℝ) * L / K) + Real.log (H / L) := by
    rw [hArg, Real.log_mul (by positivity) (by positivity)]
  have hSplit : zeroCountMainTerm q H - zeroCountMainTerm q L =
      ((H - L) / Real.pi) * Real.log ((q : ℝ) * H / K) +
      (L / Real.pi) * Real.log (H / L) := by
    change (H / Real.pi) * Real.log ((q : ℝ) * H / K) -
      (L / Real.pi) * Real.log ((q : ℝ) * L / K) = _
    rw [hLog]
    ring
  have hRatio := Real.log_le_sub_one_of_pos (show 0 < H / L by positivity)
  have hRatioTerm : (L / Real.pi) * Real.log (H / L) ≤ (H - L) / Real.pi := by
    calc
      _ ≤ (L / Real.pi) * (H / L - 1) :=
        mul_le_mul_of_nonneg_left hRatio (by positivity)
      _ = _ := by field_simp [hL0.ne', Real.pi_pos.ne'] <;> ring
  have hDiff : 0 ≤ H - L := sub_nonneg.mpr hLH
  have hWidthScale : (H - L) / Real.pi ≤ 2 := (div_le_self hDiff hπ).trans hWidth
  rw [hSplit]
  calc
    _ ≤ ((H - L) / Real.pi) * Real.log ((q : ℝ) * H) + (H - L) / Real.pi := by
      exact add_le_add (mul_le_mul_of_nonneg_left (zero_count_main_log_le q hq H hH0)
        (div_nonneg hDiff Real.pi_pos.le)) hRatioTerm
    _ = ((H - L) / Real.pi) * (1 + Real.log ((q : ℝ) * H)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hWidthScale (by
      linarith [Real.log_nonneg hbase])

set_option maxHeartbeats 2500000 in
private theorem unit_count_of_zero_count {ι : Type*}
    (q Q : ℕ) (hq : 1 ≤ q) (hqQ : q ≤ Q) (T : ℝ) (hT : 2 ≤ T)
    (F : ℂ → ℂ) (S : Finset ι) (ρ : ι → ℂ)
    (hρ : ∀ i ∈ S, 0 < (ρ i).re ∧ (ρ i).re < 1 ∧ |(ρ i).im| ≤ T ∧ F (ρ i) = 0)
    (hFiber : ∀ (A : Finset ι) (z : ℂ),
      (A.filter fun i => ρ i = z).card ≤ analyticOrderNatAt F z)
    (hCount : ∀ t : ℝ, 2 ≤ t → ∃ Z : Finset ℂ,
      (∀ z : ℂ, z ∈ Z ↔ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ t ∧ F z = 0) ∧
      |((∑ z ∈ Z, analyticOrderNatAt F z : ℕ) : ℝ) - zeroCountMainTerm q t| ≤
        zeroCountError q t)
    (n : ℤ) :
    ((S.filter fun i => ⌊(ρ i).im⌋ = n).card : ℝ) ≤ 40 * Real.log ((Q : ℝ) * T) := by
  classical
  let A := S.filter fun i => ⌊(ρ i).im⌋ = n
  let count (Z : Finset ℂ) : ℝ := (∑ z ∈ Z, analyticOrderNatAt F z : ℕ)
  change (A.card : ℝ) ≤ _
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqQ' : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
  have hQ1 : (1 : ℝ) ≤ Q := hq1.trans hqQ'
  have hQT : (2 : ℝ) ≤ (Q : ℝ) * T :=
    hT.trans (le_mul_of_one_le_left (by linarith) hQ1)
  have hQT0 : 0 < (Q : ℝ) * T := by linarith
  have hLogHalf : (1 / 2 : ℝ) ≤ Real.log ((Q : ℝ) * T) := by
    have h := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)
    norm_num at h
    exact h.trans (Real.log_le_log (by norm_num) hQT)
  have log_bound (t : ℝ) (ht : 0 < t) (htT : t ≤ 2 * T) :
      Real.log ((q : ℝ) * t) ≤ 2 * Real.log ((Q : ℝ) * T) := by
    have hprod : (q : ℝ) * t ≤ 2 * ((Q : ℝ) * T) := by
      calc
        _ ≤ (Q : ℝ) * (2 * T) := mul_le_mul hqQ' htT ht.le (Nat.cast_nonneg Q)
        _ = _ := by ring
    have hb := Real.log_le_log (mul_pos hq0 ht) hprod
    rw [Real.log_mul (by norm_num) hQT0.ne'] at hb
    linarith only [hb, Real.log_le_log (by norm_num : (0 : ℝ) < 2) hQT]
  have count_image (Z : Finset ℂ) (hAZ : A.image ρ ⊆ Z) : (A.card : ℝ) ≤ count Z := by
    change (A.card : ℝ) ≤ ((∑ z ∈ Z, analyticOrderNatAt F z : ℕ) : ℝ)
    exact_mod_cast (calc
      A.card = ∑ z ∈ A.image ρ, (A.filter fun i => ρ i = z).card :=
        Finset.card_eq_sum_card_image ρ A
      _ ≤ ∑ z ∈ A.image ρ, analyticOrderNatAt F z :=
        Finset.sum_le_sum fun z _ => hFiber A z
      _ ≤ ∑ z ∈ Z, analyticOrderNatAt F z := Finset.sum_le_sum_of_subset hAZ)
  have abs_bounds (i : ι) (hi : i ∈ A) :
      |(n : ℝ)| - 1 < |(ρ i).im| ∧ |(ρ i).im| < |(n : ℝ)| + 1 := by
    have hn := (Finset.mem_filter.mp hi).2
    have hlo : (n : ℝ) ≤ (ρ i).im := by
      simpa only [hn] using Int.floor_le (ρ i).im
    have hhi : (ρ i).im < (n : ℝ) + 1 := by
      simpa only [hn] using Int.lt_floor_add_one (ρ i).im
    have hd : |(ρ i).im - (n : ℝ)| < 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
      linarith
    have ha := abs_add_le ((ρ i).im - (n : ℝ)) (n : ℝ)
    rw [sub_add_cancel] at ha
    have hb := abs_add_le ((n : ℝ) - (ρ i).im) (ρ i).im
    rw [sub_add_cancel, abs_sub_comm (n : ℝ) (ρ i).im] at hb
    exact ⟨by linarith, by linarith⟩
  by_cases hA : A.Nonempty
  · obtain ⟨i₀, hi₀⟩ := hA
    have hCenter : |(n : ℝ)| ≤ T + 1 := by
      linarith [(abs_bounds i₀ hi₀).1, (hρ i₀ (Finset.mem_filter.mp hi₀).1).2.2.1]
    by_cases hLarge : (3 : ℝ) ≤ |(n : ℝ)|
    · let L : ℝ := |(n : ℝ)| - 1
      let H : ℝ := |(n : ℝ)| + 1
      have hL : 2 ≤ L := by dsimp [L]; linarith
      have hLH : L ≤ H := by dsimp [L, H]; linarith
      have hH : 2 ≤ H := hL.trans hLH
      have hWidth : H - L ≤ 2 := by dsimp [L, H]; linarith
      have hHT : H ≤ 2 * T := by dsimp [H]; linarith
      obtain ⟨ZL, hZL, eL⟩ := hCount L hL
      obtain ⟨ZH, hZH, eH⟩ := hCount H hH
      have hMono : ZL ⊆ ZH := by
        intro z hz
        obtain ⟨hz0, hz1, hzt, hzero⟩ := (hZL z).mp hz
        exact (hZH z).mpr ⟨hz0, hz1, hzt.trans hLH, hzero⟩
      have hAZ : A.image ρ ⊆ ZH \ ZL := by
        intro z hz
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨hz0, hz1, _, hzero⟩ := hρ i (Finset.mem_filter.mp hi).1
        have hiH : |(ρ i).im| ≤ H := (abs_bounds i hi).2.le
        have hiL : L < |(ρ i).im| := (abs_bounds i hi).1
        exact Finset.mem_sdiff.mpr ⟨(hZH _).mpr ⟨hz0, hz1, hiH, hzero⟩,
          fun hzL => (not_le_of_gt hiL) ((hZL _).mp hzL).2.2.1⟩
      have hPart : count (ZH \ ZL) + count ZL = count ZH := by
        dsimp only [count]
        exact_mod_cast (Finset.sum_sdiff (f := analyticOrderNatAt F) hMono)
      have hCard := count_image (ZH \ ZL) hAZ
      have hMain := zero_count_main_sub_le q hq L H hL hLH hWidth
      have hLogL := log_bound L (by linarith) (hLH.trans hHT)
      have hLogH := log_bound H (by linarith) hHT
      change |count ZL - zeroCountMainTerm q L| ≤ zeroCountError q L at eL
      change |count ZH - zeroCountMainTerm q H| ≤ zeroCountError q H at eH
      unfold zeroCountError at eL eH
      linarith only [hPart, hCard, hMain, hLogL, hLogH, hLogHalf,
        (abs_le.mp eL).1, (abs_le.mp eH).2]
    · have hSmall : |(n : ℝ)| < 3 := lt_of_not_ge hLarge
      obtain ⟨ZH, hZH, eH⟩ := hCount 4 (by norm_num)
      have hAZ : A.image ρ ⊆ ZH := by
        intro z hz
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨hz0, hz1, _, hzero⟩ := hρ i (Finset.mem_filter.mp hi).1
        exact (hZH _).mpr ⟨hz0, hz1, by linarith [hSmall, (abs_bounds i hi).2], hzero⟩
      have hCard := count_image ZH hAZ
      have hMain := zero_count_main_le q hq 4 (by norm_num)
      have hLogH := log_bound 4 (by norm_num) (by linarith)
      change |count ZH - zeroCountMainTerm q 4| ≤ zeroCountError q 4 at eH
      unfold zeroCountError at eH
      linarith only [hCard, hMain, hLogH, hLogHalf, (abs_le.mp eH).2]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, Finset.card_empty, Nat.cast_zero]
    linarith only [hLogHalf]

open OAI.Ostmann

set_option maxHeartbeats 2500000 in
theorem primitive_unit_ordinate_count (Q : ℕ) (T : ℝ) (hT : 2 ≤ T)
    (χ : PrimitiveComplexCharacter) (hχ : χ.modulus ≤ Q)
    (S : Finset ℕ) (hS : S ⊆ (V1 χ).V14 T) (n : ℤ) :
    ((S.filter fun i => ⌊((V1 χ).zeros i).im⌋ = n).card : ℝ) ≤
      40 * Real.log ((Q : ℝ) * T) := by
  let Z := V1 χ
  letI : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  refine unit_count_of_zero_count χ.modulus Q (by have := χ.positive; omega) hχ T hT
    χ.L S Z.zeros ?_ (V52 χ) ?_ n
  · intro i hi
    obtain ⟨hr0, hr1⟩ := Z.in_strip i
    exact ⟨hr0, hr1, (Z.V2r T i).mp (hS hi), Z.actual_zero i⟩
  · intro t ht
    exact Conjectures.Goldbach.GmDirichletZeroCount χ.modulus χ.character χ.primitive t ht

set_option maxHeartbeats 2500000 in
theorem zeta_unit_ordinate_count (T : ℝ) (hT : 2 ≤ T)
    (S : Finset Vx.V1o) (hS : S ⊆ Vx.V3b T) (n : ℤ) :
    ((S.filter fun i => ⌊i.val.1.im⌋ = n).card : ℝ) ≤ 40 * Real.log T := by
  have h := unit_count_of_zero_count 1 1 le_rfl le_rfl T hT riemannZeta S
    (fun i => i.val.1) (by
      intro i hi
      have hz : 0 < i.val.1.re ∧ i.val.1.re < 1 ∧ riemannZeta i.val.1 = 0 := i.property.1
      exact ⟨hz.1, hz.2.1, (Vx.V5l T i).mp (hS hi), hz.2.2⟩)
    Vx.Vze (by
      intro t ht
      simpa only [zeroCountMainTerm, zeroCountError, Nat.cast_one, one_mul] using
        Conjectures.Goldbach.GmDirichletZeroCountAux.ZetaCaseQ1.zeta_zero_count ht) n
  simpa only [Nat.cast_one, one_mul] using h

set_option maxHeartbeats 2500000 in
private theorem harmonic_row_of_unit_count {ι : Type*} (Q : ℕ) (hQ : 1 ≤ Q)
    (T : ℝ) (hT : 2 ≤ T) (S : Finset ι) (y : ι → ℝ) (u : ℝ) (hu : |u| ≤ T)
    (hy : ∀ i ∈ S, |y i| ≤ T)
    (hCount : ∀ n : ℤ, ((S.filter fun i => ⌊y i⌋ = n).card : ℝ) ≤
      40 * Real.log ((Q : ℝ) * T)) :
    (∑ i ∈ S, 1 / (1 + |u - y i|)) ≤ 800 * Real.log ((Q : ℝ) * T)^2 := by
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQT : (2 : ℝ) ≤ (Q : ℝ) * T :=
    hT.trans (le_mul_of_one_le_left (by linarith) hQ1)
  have hL : 0 ≤ Real.log ((Q : ℝ) * T) :=
    Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans hQT)
  have hB : 0 ≤ 40 * Real.log ((Q : ℝ) * T) := by positivity
  have hh := Vjr.V15d S y u T (40 * Real.log ((Q : ℝ) * T))
    (by linarith) hu hB hy hCount
  calc
    _ ≤ _ := hh
    _ ≤ 4 * (40 * Real.log ((Q : ℝ) * T)) * (5 * Real.log ((Q : ℝ) * T)) :=
      mul_le_mul_of_nonneg_left (Vjr.V18v Q hQ T hT) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 2500000 in
theorem primitive_harmonic_row_all (Q : ℕ) (hQ : 1 ≤ Q) (T : ℝ) (hT : 2 ≤ T)
    (χ : PrimitiveComplexCharacter) (hχ : χ.modulus ≤ Q)
    (S : Finset ℕ) (hS : S ⊆ (V1 χ).V14 T) (i : ℕ) (hi : i ∈ S) :
    (∑ j ∈ S, 1 / (1 + |((V1 χ).zeros i).im - ((V1 χ).zeros j).im|)) ≤
      800 * Real.log ((Q : ℝ) * T)^2 := by
  let Z := V1 χ
  exact harmonic_row_of_unit_count Q hQ T hT S (fun j => (Z.zeros j).im) (Z.zeros i).im
    ((Z.V2r T i).mp (hS hi)) (fun j hj => (Z.V2r T j).mp (hS hj))
    (primitive_unit_ordinate_count Q T hT χ hχ S hS)

set_option maxHeartbeats 2500000 in
theorem zeta_harmonic_row_all (T : ℝ) (hT : 2 ≤ T) (S : Finset Vx.V1o)
    (hS : S ⊆ Vx.V3b T) (i : Vx.V1o) (hi : i ∈ S) :
    (∑ j ∈ S, 1 / (1 + |i.val.1.im - j.val.1.im|)) ≤ 800 * (Real.log T)^2 := by
  have h := harmonic_row_of_unit_count 1 le_rfl T hT S (fun j => j.val.1.im) i.val.1.im
    ((Vx.V5l T i).mp (hS hi)) (fun j hj => (Vx.V5l T j).mp (hS hj)) (by
      intro n
      simpa only [Nat.cast_one, one_mul] using zeta_unit_ordinate_count T hT S hS n)
  simpa only [Nat.cast_one, one_mul] using h

end

end PacketFixedWindow
end

section
open Finset
open scoped BigOperators

namespace PacketFixedWindow

open OAI.Ostmann V82 V6i V1e Vx Vex Vbt V7e V86

set_option maxHeartbeats 2500000 in
private theorem backward_difference_error_le (f : ℝ → ℂ) (E q X y h δ : ℝ)
    (hE : 0 ≤ E) (hq : 1 ≤ q) (hqX : q ≤ X) (hX : 4 ≤ X)
    (hy : y ∈ Set.Icc X (2 * X)) (hh : 0 ≤ h) (hhX : h ≤ X)
    (hδ : 0 < δ) (hδX : δ ≤ X / 2)
    (hf : ∀ u : ℝ, 1 ≤ u → ‖f u‖ ≤ E * Real.sqrt u * (1 + Real.log q)) :
    ‖V1c f y h δ‖ ≤ 208 * E * (Real.sqrt X * Real.log X / δ) := by
  have hlogX := V86.V23g X hX
  have hlogq : Real.log q ≤ Real.log X := Real.log_le_log (by linarith) hqX
  have hfactor : 1 + Real.log q ≤ 26 * Real.log X := by
    linarith
  have hfactor0 : 0 ≤ 1 + Real.log q := by
    linarith [Real.log_nonneg hq]
  have hb (u : ℝ) (hu : X / 2 ≤ u) (huX : u ≤ 3 * X) :
      ‖f u‖ ≤ 52 * E * Real.sqrt X * Real.log X := by
    have hu1 : 1 ≤ u := by linarith
    have hSqrt : Real.sqrt u ≤ 2 * Real.sqrt X := by
      calc
        _ ≤ Real.sqrt (4 * X) := Real.sqrt_le_sqrt (by linarith)
        _ = _ := by rw [Real.sqrt_mul (by norm_num)]; norm_num
    calc
      _ ≤ E * Real.sqrt u * (1 + Real.log q) := hf u hu1
      _ = E * (Real.sqrt u * (1 + Real.log q)) := by ring
      _ ≤ E * ((2 * Real.sqrt X) * (26 * Real.log X)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hSqrt hfactor hfactor0 (by positivity)) hE
      _ = _ := by ring
  have he := Vun f y h δ (52 * E * Real.sqrt X * Real.log X) hδ
    (hb (y + h) (by linarith [hy.1]) (by linarith [hy.2]))
    (hb (y + h - δ) (by linarith [hy.1]) (by linarith [hy.2]))
    (hb y (by linarith [hy.1]) (by linarith [hy.2]))
    (hb (y - δ) (by linarith [hy.1]) (by linarith [hy.2]))
  exact he.trans_eq (by ring)

/- The primitive-character short-window formula at scales \(Q \le X\). -/
set_option maxHeartbeats 2500000 in
theorem primitive_short_window_explicit_formula :
    ∃ D : ℝ, 0 < D ∧ ∀ Q : ℕ, 1 ≤ Q → ∀ (X y δ U : ℝ) (h : ℕ),
      4 ≤ X → y ∈ Set.Icc X (2 * X) → (h : ℝ) ≤ X → 1 ≤ δ → δ ≤ X / 2 → 2 ≤ U →
      (Q : ℝ) ≤ X →
      ∀ χ : PrimitiveComplexCharacter, χ.modulus ≤ Q →
      ‖V4q χ h y +
        V3q (fun u => ∑ i ∈ (V1 χ).V14 U,
          Ve u (h : ℝ) ((V1 χ).zeros i)) δ y‖ ≤
        D * (δ * Real.log X + Real.sqrt X * Real.log X / δ +
          (Q : ℝ)^2 * X^2 * Real.log ((Q : ℝ) * U) / (δ * U)) := by
  obtain ⟨E, hE, hbound⟩ := Vt5
  have hT := Vj5
  refine ⟨20 + 208 * E + V38, by positivity, ?_⟩
  intro Q hQ X y δ U h hX hy hhX hδ hδX hU hQX χ hχ
  have hX2 : 2 ≤ X := by linarith
  have hδp : 0 < δ := by linarith
  have hyδ : δ < y := by linarith [hy.1]
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hq : 1 ≤ (χ.modulus : ℝ) := by exact_mod_cast χ.positive
  have hqQ : (χ.modulus : ℝ) ≤ Q := by exact_mod_cast hχ
  have hQr : 1 ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hlogU : 0 ≤ Real.log ((Q : ℝ) * U) := Real.log_nonneg (by nlinarith)
  obtain ⟨c, hc⟩ := hbound χ
  have huns := V1co χ h X y δ hX2 hy hhX hδ hδX
  have hrem := backward_difference_error_le (V7p χ c)
    E χ.modulus X y h δ hE.le hq (hqQ.trans hQX) hX hy hh hhX hδp hδX hc
  have hori := V1wr χ X y h δ hX2 hy hh hhX hδ hδX
  have htail := V1t6 Q hQ χ hχ X y h δ U hX2 hy hh hhX hδp hδX hU
  have hid := V172 χ c y h δ U hδp hyδ hh
  have hn := V1gu (V4q χ h y) _ _ _ _ _ hid
  have hs : ‖V4q χ h y +
      V3q (fun u => ∑ i ∈ (V1 χ).V14 U,
        Ve u (h : ℝ) ((V1 χ).zeros i)) δ y‖ ≤
      18 * (δ * Real.log X) + (208 * E) * (Real.sqrt X * Real.log X / δ) +
        V38 * ((Q : ℝ)^2 * X^2 * Real.log ((Q : ℝ) * U) / (δ * U)) := by
    linarith
  exact hs.trans (Vwl E (δ * Real.log X) (Real.sqrt X * Real.log X / δ)
    ((Q : ℝ)^2 * X^2 * Real.log ((Q : ℝ) * U) / (δ * U)) hE
    (by positivity) (by positivity) (by positivity))

end PacketFixedWindow
end

section
namespace PacketFixedWindowGeometry

set_option maxHeartbeats 2500000 in
theorem density_base_le {n X Q h : ℝ}
    (hn : 1 ≤ n) (hX : X ≤ n) (hh : 0 < h)
    (hBand : n ^ (1 / 5 : ℝ) * Q ^ 2 ≤ h) :
    Q ^ 2 * X / h ≤ n ^ (4 / 5 : ℝ) := by
  have hn₀ := zero_lt_one.trans_le hn
  apply (div_le_iff₀ hh).2
  calc
    Q ^ 2 * X ≤ Q ^ 2 * n := mul_le_mul_of_nonneg_left hX (sq_nonneg _)
    _ = n ^ (4 / 5 : ℝ) * (n ^ (1 / 5 : ℝ) * Q ^ 2) := by
      rw [← mul_assoc, ← Real.rpow_add hn₀, show (4 / 5 : ℝ) + 1 / 5 = 1 by norm_num,
        Real.rpow_one, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hBand (Real.rpow_nonneg hn₀.le _)

set_option maxHeartbeats 2500000 in
theorem squared_error_scale_le {n Q h : ℝ}
    (hn : 1 ≤ n) (hMin : n ^ (7 / 20 : ℝ) ≤ h)
    (hBand : n ^ (1 / 5 : ℝ) * Q ^ 2 ≤ h) :
    Q ^ 2 * n ^ (1 / 2 : ℝ) / h ^ 2 ≤ n ^ (-(1 / 20 : ℝ)) := by
  have hn₀ := zero_lt_one.trans_le hn
  have hMin₀ : 0 < n ^ (7 / 20 : ℝ) := Real.rpow_pos_of_pos hn₀ _
  have hh := hMin₀.trans_le hMin
  have hProd : Q ^ 2 * n ^ (11 / 20 : ℝ) ≤ h ^ 2 := by
    calc
      _ = n ^ (7 / 20 : ℝ) * (n ^ (1 / 5 : ℝ) * Q ^ 2) := by
        rw [← mul_assoc, ← Real.rpow_add hn₀, show (7 / 20 : ℝ) + 1 / 5 = 11 / 20 by norm_num,
          mul_comm]
      _ ≤ h * h := mul_le_mul hMin hBand
        (mul_nonneg (Real.rpow_nonneg hn₀.le _) (sq_nonneg _)) hh.le
      _ = h ^ 2 := (pow_two h).symm
  apply (div_le_iff₀ (pow_pos hh 2)).2
  calc
    _ = (Q ^ 2 * n ^ (11 / 20 : ℝ)) * n ^ (-(1 / 20 : ℝ)) := by
      rw [mul_assoc, ← Real.rpow_add hn₀, show (11 / 20 : ℝ) + -(1 / 20) = 1 / 2 by norm_num]
    _ ≤ h ^ 2 * n ^ (-(1 / 20 : ℝ)) :=
      mul_le_mul_of_nonneg_right hProd (Real.rpow_nonneg hn₀.le _)
    _ = _ := mul_comm _ _

set_option maxHeartbeats 2500000 in
theorem selected_radius_le_window {n q Q : ℝ}
    (hn : 1 ≤ n) (hQ₀ : 0 ≤ Q) (hQ : Q ≤ 2 * q) :
    1 / (30 * max (n ^ (7 / 20 : ℝ)) (n ^ (1 / 5 : ℝ) * q ^ 2)) ≤
      1 / (6 * ((⌈max (n ^ (7 / 20 : ℝ)) (n ^ (1 / 5 : ℝ) * Q ^ 2)⌉₊ : ℕ) : ℝ)) := by
  let U := max (n ^ (7 / 20 : ℝ)) (n ^ (1 / 5 : ℝ) * q ^ 2)
  let V := max (n ^ (7 / 20 : ℝ)) (n ^ (1 / 5 : ℝ) * Q ^ 2)
  have hU : 1 ≤ U := (Real.one_le_rpow hn (by norm_num)).trans (le_max_left _ _)
  have hV : 1 ≤ V := (Real.one_le_rpow hn (by norm_num)).trans (le_max_left _ _)
  have hQsq : Q ^ 2 ≤ 4 * q ^ 2 := by
    exact (pow_le_pow_left₀ hQ₀ hQ 2).trans_eq (by ring)
  have hVle : V ≤ 4 * U := by
    change max (n ^ (7 / 20 : ℝ)) (n ^ (1 / 5 : ℝ) * Q ^ 2) ≤ 4 * U
    apply max_le
    · have hPower : n ^ (7 / 20 : ℝ) ≤ U := le_max_left _ _
      exact hPower.trans (by linarith only [hU])
    · calc
        n ^ (1 / 5 : ℝ) * Q ^ 2 ≤ n ^ (1 / 5 : ℝ) * (4 * q ^ 2) :=
          mul_le_mul_of_nonneg_left hQsq (by positivity)
        _ = 4 * (n ^ (1 / 5 : ℝ) * q ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  have hCeil : ((⌈V⌉₊ : ℕ) : ℝ) ≤ 5 * U := by
    have h := Nat.ceil_lt_add_one (zero_le_one.trans hV)
    linarith
  have hCeil₀ : 0 < ((⌈V⌉₊ : ℕ) : ℝ) := zero_lt_one.trans_le (hV.trans (Nat.le_ceil V))
  change 1 / (30 * U) ≤ 1 / (6 * ((⌈V⌉₊ : ℕ) : ℝ))
  exact div_le_div_of_nonneg_left zero_le_one (mul_pos (by norm_num) hCeil₀)
    (by linarith only [hCeil])

end PacketFixedWindowGeometry
end

section
open Finset MeasureTheory
open scoped BigOperators Interval

namespace PacketFixedZeroWindow

/- The fixed additive window has the lower of the short-window and large-ordinate
energy bounds. A usable harmonic row estimate applies to any finite strip family. -/
set_option maxHeartbeats 2500000 in
theorem window_energy_le {ι : Type*} (S : Finset ι) (ρ : ι → ℂ)
    (X h T R : ℝ) (hX : 0 < X) (hh : 0 < h) (hhX : h ≤ X)
    (hT : 0 < T) (hR : 0 ≤ R)
    (hρ₀ : ∀ i ∈ S, 0 < (ρ i).re) (hρ₁ : ∀ i ∈ S, (ρ i).re ≤ 1)
    (hOrdinate : 1 < T * h / X → ∀ i ∈ S, T ≤ |(ρ i).im|)
    (hRow : ∀ i ∈ S, (∑ j ∈ S, 1 / (1 + |(ρ i).im - (ρ j).im|)) ≤ R) :
    (∫ y in X..2 * X, ‖∑ i ∈ S, V1e.Ve y h (ρ i)‖^2) ≤
      520 * h^2 * X * R / (max 1 (T * h / X))^2 *
        (∑ i ∈ S, X ^ (2 * (ρ i).re - 2)) := by
  let weight := ∑ i ∈ S, X ^ (2 * (ρ i).re - 2)
  have hWeight : 0 ≤ weight := Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg hX.le _)
  have hρ₀' : ∀ i ∈ S, 0 ≤ (ρ i).re := fun i hi => (hρ₀ i hi).le
  by_cases hSmall : T * h / X ≤ 1
  · rw [max_eq_left hSmall, one_pow, div_one]
    have hPowers := Vid.V1r0 S (fun _ => (1 : ℂ)) ρ X R 1 hX hR hρ₀' hρ₁
      (fun _ _ => by simp) hRow
    simp only [one_mul, one_pow, mul_one] at hPowers
    calc
      _ ≤ (h / X)^2 * (∫ u in X..4 * X, ‖∑ i ∈ S, (u : ℂ) ^ (ρ i)‖^2) :=
        V1e.V1dq S ρ hρ₀ X h hX hh.le hhX
      _ ≤ (h / X)^2 * (130 * X^3 * R * weight) :=
        mul_le_mul_of_nonneg_left hPowers (sq_nonneg _)
      _ = 130 * h^2 * X * R * weight := by field_simp [hX.ne'] <;> ring
      _ ≤ _ := by
        change 130 * h^2 * X * R * weight ≤ 520 * h^2 * X * R * weight
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg h)) hX.le) hR) hWeight
  · have hLarge := lt_of_not_ge hSmall
    rw [max_eq_right hLarge.le]
    have hA (i : ι) (hi : i ∈ S) : ‖(1 : ℂ) / ρ i‖ ≤ 1 / T := by
      rw [norm_div, norm_one]
      exact div_le_div_of_nonneg_left zero_le_one hT
        ((hOrdinate hLarge i hi).trans (Complex.abs_im_le_norm _))
    have hPowers := Vid.V1r0 S (fun i => (1 : ℂ) / ρ i) ρ X R (1 / T) hX hR hρ₀' hρ₁ hA hRow
    calc
      _ ≤ 4 * (∫ u in X..4 * X, ‖∑ i ∈ S, ((1 : ℂ) / ρ i) * (u : ℂ) ^ (ρ i)‖^2) :=
        V1e.V1p0 S ρ X h hX hh.le hhX
      _ ≤ 4 * (130 * (1 / T)^2 * X^3 * R * weight) :=
        mul_le_mul_of_nonneg_left hPowers (by norm_num)
      _ = 520 * h^2 * X * R / (T * h / X)^2 * weight := by
        field_simp [hX.ne', hT.ne', hh.ne'] <;> ring

end PacketFixedZeroWindow
end

section
open MeasureTheory
open scoped Interval

namespace PacketFixedZeroWindow

/- A backward smoothing average is bounded by the two adjacent dyadic window energies. -/
set_option maxHeartbeats 2500000 in
theorem backward_smoothing_energy_le (f : ℝ → ℂ) (X δ : ℝ)
    (hX : 0 < X) (hδ : 0 < δ) (hδX : δ ≤ X / 2)
    (hf : ContinuousOn f (Set.Icc (X / 2) (2 * X))) :
    (∫ y in X..2 * X, ‖V6i.V3q f δ y‖^2) ≤
      (∫ y in X / 2..X, ‖f y‖^2) + (∫ y in X..2 * X, ‖f y‖^2) := by
  have hLeft : X / 2 ≤ X - δ := by linarith
  have hMid : X / 2 ≤ X := by linarith
  have hRight : X ≤ 2 * X := by linarith
  have hNorm := hf.norm.pow 2
  have hInt : IntervalIntegrable (fun y => ‖f y‖^2) volume (X / 2) (2 * X) :=
    ContinuousOn.intervalIntegrable_of_Icc (hMid.trans hRight) hNorm
  have hFirst : IntervalIntegrable (fun y => ‖f y‖^2) volume (X / 2) X :=
    ContinuousOn.intervalIntegrable_of_Icc hMid
      (hNorm.mono (fun _ hy => ⟨hy.1, hy.2.trans hRight⟩))
  have hSecond : IntervalIntegrable (fun y => ‖f y‖^2) volume X (2 * X) :=
    ContinuousOn.intervalIntegrable_of_Icc hRight
      (hNorm.mono (fun _ hy => ⟨hMid.trans hy.1, hy.2⟩))
  have hAvg := V6i.V1qh f X δ hX.le hδ
    (hf.mono (fun _ hy => ⟨hLeft.trans hy.1, hy.2⟩))
  have hSubset := intervalIntegral.integral_mono_interval hLeft
    (show X - δ ≤ 2 * X by linarith) (le_refl (2 * X))
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) hInt
  exact hAvg.trans (hSubset.trans_eq
    (intervalIntegral.integral_add_adjacent_intervals hFirst hSecond).symm)

end PacketFixedZeroWindow
end

section
section

namespace WideSmallProvider

/-!
The small-odd near-zero exclusion from the Jenkins-accepted
`Conjectures.Cuts.Task53f4048aba99b0156954db4b` at commit
`580f366cc0686c8f0db83c380dbd1da24b5b343f`, with the denominator
cutoff exponent widened to `2/5` and the short-height exponent set to `1/100`.
The real-part gap is the same as in that proof.
-/

namespace PacketResidualPrincipal

set_option maxHeartbeats 2500000 in
def poleLog (n : ℕ) : ℕ := Nat.log 2 (n+2)

set_option maxHeartbeats 2500000 in
noncomputable def poleCutoff (n : ℕ) : ℕ := ⌊(n:ℝ)^(2/5:ℝ)⌋₊

set_option maxHeartbeats 2500000 in
theorem poleCutoff_le (n : ℕ) (hn : 1 ≤ n) : poleCutoff n ≤ n := by
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold poleCutoff
  apply Nat.floor_le_of_le
  exact (Real.rpow_le_rpow_of_exponent_le hnR (show (2/5:ℝ) ≤ 1 by norm_num)).trans_eq
    (Real.rpow_one (n:ℝ))

set_option maxHeartbeats 2500000 in
def poleOddPart (q : ℕ) : ℕ := q / 2^(q.factorization 2)

end PacketResidualPrincipal

namespace PacketCanonicalDiscrepancy

set_option maxHeartbeats 2500000 in
noncomputable def cutoff (n : ℕ) : ℕ := ⌊(n : ℝ)^(2/5 : ℝ)⌋₊

end PacketCanonicalDiscrepancy

noncomputable section

namespace PacketCorrectionPartition

set_option maxHeartbeats 2500000 in
def shortHeight (n P r : ℕ) : ℝ := 32 * (n : ℝ)^(1/100 : ℝ) * (P : ℝ) / (r : ℝ)

set_option maxHeartbeats 2500000 in
def realGap (n : ℕ) : ℝ := 3000 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)

set_option maxHeartbeats 2500000 in
def near (n P r : ℕ) (z : ℂ) : Prop :=
  |z.im| < shortHeight n P r ∧ 1-realGap n < z.re

set_option maxHeartbeats 2500000 in
def far (n P r : ℕ) (z : ℂ) : Prop :=
  |z.im| < shortHeight n P r ∧ z.re ≤ 1-realGap n

set_option maxHeartbeats 2500000 in
def high (n P r : ℕ) (z : ℂ) : Prop :=
  shortHeight n P r ≤ |z.im|

end PacketCorrectionPartition

end

section

namespace PacketSmallOddResidual

open Finset
open scoped Classical

noncomputable section

set_option maxHeartbeats 2500000 in
private theorem primeFactors_weight_le_two_mul_oddPart (q : ℕ) [NeZero q] :
    (2 : ℕ)^q.primeFactors.card ≤ 2 * ordCompl[2] q := by
  let d := ordCompl[2] q
  let k := q.factorization 2
  have hd : 0 < d := Nat.ordCompl_pos 2 (NeZero.ne q)
  have heq : q = 2^k * d := (Nat.ordProj_mul_ordCompl_eq_self q 2).symm
  have hsub : q.primeFactors ⊆ insert 2 d.primeFactors := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    rw [heq] at hpd
    rcases hprime.dvd_mul.mp hpd with hTwo | hOdd
    · have hpTwo := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) (hprime.dvd_of_dvd_pow hTwo)
      exact mem_insert.mpr (Or.inl (Nat.le_antisymm hpTwo hprime.two_le))
    · exact mem_insert.mpr (Or.inr (Nat.mem_primeFactors.mpr ⟨hprime,hOdd,hd.ne'⟩))
  have hcard : q.primeFactors.card ≤ d.primeFactors.card + 1 :=
    (card_le_card hsub).trans (card_insert_le _ _)
  have hdWeight : (2 : ℕ)^d.primeFactors.card ≤ d := calc
    _ = ∏ _ ∈ d.primeFactors, (2 : ℕ) := by simp
    _ ≤ ∏ p ∈ d.primeFactors, p := Finset.prod_le_prod' fun p hp =>
      (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ d := Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d)
  calc
    _ ≤ (2 : ℕ)^(d.primeFactors.card+1) := pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hcard
    _ = 2 * (2 : ℕ)^d.primeFactors.card := pow_succ' _ _
    _ ≤ 2*d := Nat.mul_le_mul_left _ hdWeight

set_option maxHeartbeats 2500000 in
private theorem norm_eulerFactors_le {q : ℕ} [NeZero q] {r : ℕ}
    (χ : DirichletCharacter ℂ r) (s : ℂ) (hs : 0 ≤ s.re) :
    ‖∏ p ∈ q.primeFactors, (1 - χ (p : ZMod r) * (p : ℂ)^(-s))‖ ≤
      2 * ((ordCompl[2] q : ℕ) : ℝ) := by
  have hFactor (p : ℕ) (hp : p ∈ q.primeFactors) :
      ‖(1 : ℂ) - χ (p : ZMod r) * (p : ℂ)^(-s)‖ ≤ 2 := by
    have hpPrime := Nat.prime_of_mem_primeFactors hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpPrime.one_lt.le
    have hPow : (p : ℝ)^(-s.re) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hp1 (neg_nonpos.mpr hs)
    have hTriangle := norm_sub_le (1 : ℂ) (χ (p : ZMod r) * (p : ℂ)^(-s))
    rw [norm_one,norm_mul,Complex.norm_natCast_cpow_of_pos hpPrime.pos,Complex.neg_re] at hTriangle
    have hProduct := mul_le_mul (χ.norm_le_one (p : ZMod r)) hPow
      (Real.rpow_nonneg (Nat.cast_nonneg p) _) (by norm_num : (0 : ℝ) ≤ 1)
    linarith only [hTriangle,hProduct]
  rw [norm_prod]
  calc
    _ ≤ ∏ _ ∈ q.primeFactors, (2 : ℝ) :=
      prod_le_prod₀ (fun _ _ => norm_nonneg _) hFactor
    _ = (2 : ℝ)^q.primeFactors.card := by simp
    _ ≤ _ := by
      have h : ((2^q.primeFactors.card : ℕ) : ℝ) ≤ ((2*ordCompl[2] q : ℕ) : ℝ) :=
        Nat.cast_le.mpr (primeFactors_weight_le_two_mul_oddPart q)
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h

set_option maxHeartbeats 2500000 in
theorem inducing_character_ne_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) : χ.primitiveCharacter ≠ 1 := by
  intro h
  apply hχ
  rw [← χ.changeLevel_primitiveCharacter,h,DirichletCharacter.changeLevel_one]

set_option maxHeartbeats 2500000 in
theorem norm_LFunction_le_primitive {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s : ℂ} (hs : 0 ≤ s.re) :
    let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    ‖χ.LFunction s‖ ≤ (2 * ((ordCompl[2] q : ℕ) : ℝ)) * ‖χ.primitiveCharacter.LFunction s‖ := by
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hChange := DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level
    χ.primitiveCharacter (s := s) (Or.inl (inducing_character_ne_one χ hχ))
  rw [χ.changeLevel_primitiveCharacter] at hChange
  rw [hChange,norm_mul]
  have hEuler := norm_eulerFactors_le (q := q) χ.primitiveCharacter s hs
  simpa only [mul_comm] using
    mul_le_mul_of_nonneg_left hEuler (norm_nonneg (χ.primitiveCharacter.LFunction s))

end
end PacketSmallOddResidual

end

section

namespace PacketSmallRadical

/- The dyadic scale of the degree at height logarithm H. -/
set_option maxHeartbeats 2500000 in
def smallOddDyadicIndex (H : ℕ) : ℕ :=
  Nat.log 2 H / 32

set_option maxHeartbeats 2500000 in
def smallOddDegree (H : ℕ) : ℕ :=
  2 ^ smallOddDyadicIndex H

/- The quotient used by Binary13.dD.gP for the Postnikov level. -/
set_option maxHeartbeats 2500000 in
def smallOddPostnikovLevel (k K : ℕ) : ℕ :=
  (2 * k) / (2 * K + 1)

/- The first dyadic exponent for the head and tail decomposition. -/
set_option maxHeartbeats 2500000 in
def smallOddHeadCutoff (H K : ℕ) : ℕ :=
  (200 * H + K - 1) / K

set_option maxHeartbeats 2500000 in
theorem smallOddDegree_bounds {H : ℕ} (hH : 0 < H) :
    smallOddDegree H ^ 32 ≤ H ∧ H < (2 * smallOddDegree H) ^ 32 := by
  let j := smallOddDyadicIndex H
  have hj : j * 32 ≤ Nat.log 2 H := Nat.div_mul_le_self _ _
  have hj' : Nat.log 2 H < (j + 1) * 32 := by
    simpa only [j, smallOddDyadicIndex, Nat.mul_comm] using
      (Nat.lt_mul_div_succ (Nat.log 2 H) (by decide : 0 < (32 : ℕ)))
  change (2 ^ j) ^ 32 ≤ H ∧ H < (2 * 2 ^ j) ^ 32
  constructor
  · rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hj).trans
      (Nat.pow_log_le_self 2 hH.ne')
  · calc
      H < 2 ^ (Nat.log 2 H).succ := Nat.lt_pow_succ_log_self (by decide) H
      _ ≤ 2 ^ ((j + 1) * 32) := Nat.pow_le_pow_right (by decide)
        (Nat.succ_le_of_lt hj')
      _ = (2 * 2 ^ j) ^ 32 := by
        rw [pow_mul, show (2 : ℕ) ^ (j + 1) = 2 * 2 ^ j from Nat.pow_succ']

set_option maxHeartbeats 2500000 in
theorem smallOddDyadicIndex_ge {H J : ℕ} (hH : 2 ^ (32 * J) ≤ H) :
    J ≤ smallOddDyadicIndex H := by
  have hlog : 32 * J ≤ Nat.log 2 H := Nat.le_log_of_pow_le (by decide) hH
  exact (Nat.le_div_iff_mul_le (by decide : 0 < (32 : ℕ))).2 (by omega)

set_option maxHeartbeats 2500000 in
theorem smallOddDegree_ge {H J : ℕ} (hH : 2 ^ (32 * J) ≤ H) :
    2 ^ J ≤ smallOddDegree H :=
  Nat.pow_le_pow_right (by decide) (smallOddDyadicIndex_ge hH)

/- The floor quotient has the degree and density margins needed in the large k range. -/
set_option maxHeartbeats 2500000 in
theorem smallOddPostnikovLevel_bounds {k K : ℕ} (hK : 128 ≤ K) (hk : K ^ 8 ≤ k) :
    let s := smallOddPostnikovLevel k K
    K ^ 2 ≤ s ∧ 20 * K ≤ s ∧ 8 * K + 2 ≤ s ∧ s * K ≤ k ∧
      99 * k ≤ 100 * (s * K) := by
  let s := smallOddPostnikovLevel k K
  change K ^ 2 ≤ s ∧ 20 * K ≤ s ∧ 8 * K + 2 ≤ s ∧ s * K ≤ k ∧
    99 * k ≤ 100 * (s * K)
  have hKpos : 0 < K := by omega
  have hden : 0 < 2 * K + 1 := by omega
  have hK4 : K ^ 4 ≤ k := (Nat.pow_le_pow_right hKpos (by decide)).trans hk
  have hdouble : 2 * K ≤ K ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  have hLarge : K ^ 2 ≤ s := by
    apply (Nat.le_div_iff_mul_le hden).2
    calc
      _ ≤ K ^ 2 * (2 * K ^ 2) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * K ^ 4 := by ring
      _ ≤ 2 * k := Nat.mul_le_mul_left _ hK4
  have htwenty : 20 * K ≤ s := by
    apply le_trans _ hLarge
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  have hfloor : (2 * K + 1) * s ≤ 2 * k := Nat.mul_div_le _ _
  have hfloorSucc : 2 * k < (2 * K + 1) * (s + 1) :=
    Nat.lt_mul_div_succ (2 * k) hden
  have hupper : s * K ≤ k := by nlinarith only [hfloor]
  have hwidth : 2 * K + 1 ≤ s := by omega
  have hlower : k < s * K + s := by nlinarith only [hfloorSucc, hwidth]
  have hmargin : 99 * s ≤ s * K := calc
    _ = s * 99 := Nat.mul_comm _ _
    _ ≤ _ := Nat.mul_le_mul_left s (by omega)
  exact ⟨hLarge, htwenty, by omega, hupper, by nlinarith only [hlower, hmargin]⟩

/- An explicit threshold absorbs the odd part bounded by a fixed power of H. -/
set_option maxHeartbeats 2500000 in
theorem smallOddOddPartExponent_le {H B k : ℕ}
    (hH : 2 ^ (32 * max 7 (32 * B)) ≤ H) (hk : smallOddDegree H ^ 8 ≤ k) :
    32 * B * (smallOddDyadicIndex H + 1) ≤
      smallOddPostnikovLevel k (smallOddDegree H) := by
  have hK : 128 ≤ smallOddDegree H := by
    change (2 : ℕ) ^ 7 ≤ smallOddDegree H
    exact Nat.pow_le_pow_right (by decide)
      ((le_max_left _ _).trans (smallOddDyadicIndex_ge hH))
  have hB : 32 * B ≤ smallOddDegree H :=
    (le_max_right _ _).trans (Nat.lt_two_pow_self.le.trans (smallOddDegree_ge hH))
  have hj : smallOddDyadicIndex H + 1 ≤ smallOddDegree H := Nat.lt_two_pow_self
  exact (Nat.mul_le_mul hB hj).trans
    ((pow_two (smallOddDegree H)).ge.trans (smallOddPostnikovLevel_bounds hK hk).1)

set_option maxHeartbeats 2500000 in
theorem smallOddOddPart_le_pow_level {H B k d : ℕ} (hd : d ≤ H ^ B)
    (hH : 2 ^ (32 * max 7 (32 * B)) ≤ H) (hk : smallOddDegree H ^ 8 ≤ k) :
    d ≤ 2 ^ smallOddPostnikovLevel k (smallOddDegree H) := by
  have hHpos : 0 < H := (Nat.pow_pos (by decide : 0 < (2 : ℕ))).trans_le hH
  calc
    d ≤ H ^ B := hd
    _ ≤ ((2 * smallOddDegree H) ^ 32) ^ B :=
      Nat.pow_le_pow_left (smallOddDegree_bounds hHpos).2.le _
    _ = 2 ^ (32 * B * (smallOddDyadicIndex H + 1)) := by
      rw [show 2 * smallOddDegree H = (2 : ℕ) ^ (smallOddDyadicIndex H + 1)
        from Nat.pow_succ'.symm, ← pow_mul, ← pow_mul]
      congr 1
      ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (smallOddOddPartExponent_le hH hk)

/- The moment order of DyadicCellShortPrimeFloor is below the dyadic cutoff. -/
set_option maxHeartbeats 2500000 in
theorem smallOddMomentOrder_le {H k : ℕ} (hK : 128 ≤ smallOddDegree H)
    (hk : smallOddDegree H ^ 8 ≤ k) :
    (10 * smallOddDegree H + 1) * smallOddDegree H ≤ 2 ^ (k / 100) := by
  let K := smallOddDegree H
  let j := smallOddDyadicIndex H
  change (10 * K + 1) * K ≤ _
  have hj : j + 1 ≤ K := Nat.lt_two_pow_self
  have hKpos : 0 < K := by omega
  have hK2 : 400 ≤ K ^ 2 :=
    (by decide : 400 ≤ (128 : ℕ) ^ 2).trans (Nat.pow_le_pow_left hK 2)
  have hK3 : K ^ 3 ≤ k := (Nat.pow_le_pow_right hKpos (by decide)).trans hk
  have h400 : 400 * K ≤ k := calc
    _ ≤ K ^ 2 * K := Nat.mul_le_mul_right _ hK2
    _ = K ^ 3 := (Nat.pow_succ _ _).symm
    _ ≤ k := hK3
  have hexp : 4 + 2 * j ≤ k / 100 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < (100 : ℕ))).2 (by omega)
  calc
    _ ≤ (16 * K) * K := Nat.mul_le_mul_right _ (by omega)
    _ = 16 * K ^ 2 := by ring
    _ = 2 ^ (4 + 2 * j) := by
      change 16 * ((2 : ℕ) ^ j) ^ 2 = _
      rw [pow_add, ← pow_mul, Nat.mul_comm 2 j]
      rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hexp

set_option maxHeartbeats 2500000 in
theorem smallOddMomentExponent_le_k {k K : ℕ} (hK : 128 ≤ K) (hk : K ^ 8 ≤ k) :
    let r := (10 * K + 1) * K
    7800 * (2 * r * r) ≤ k := by
  let r := (10 * K + 1) * K
  change 7800 * (2 * r * r) ≤ k
  have hr : r ≤ 11 * K ^ 2 := calc
    _ ≤ (11 * K) * K := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring
  have hr' : 2 * r * r ≤ 242 * K ^ 4 := calc
    _ ≤ 2 * (11 * K ^ 2) * (11 * K ^ 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hr) hr
    _ = _ := by ring
  have hnum : 7800 * 242 ≤ K ^ 4 :=
    (by decide : 7800 * 242 ≤ (128 : ℕ) ^ 4).trans (Nat.pow_le_pow_left hK 4)
  calc
    _ ≤ 7800 * (242 * K ^ 4) := Nat.mul_le_mul_left _ hr'
    _ = (7800 * 242) * K ^ 4 := by ring
    _ ≤ K ^ 4 * K ^ 4 := Nat.mul_le_mul_right _ hnum
    _ = K ^ 8 := (pow_add K 4 4).symm
    _ ≤ k := hk

set_option maxHeartbeats 2500000 in
theorem smallOddMomentPrefactor_le_pow {R K : ℕ} (hR : R + 32 ≤ K) :
    R + K + 32 ≤ 2 ^ K := by
  have hdouble : ∀ j : ℕ, 2 * j ≤ 2 ^ j
    | 0 => by decide
    | j + 1 => by
      rw [show (2 : ℕ) ^ (j + 1) = 2 * 2 ^ j from Nat.pow_succ']
      exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self
  exact (show R + K + 32 ≤ 2 * K by omega).trans (hdouble K)

set_option maxHeartbeats 2500000 in
theorem smallOddHeadCutoff_bounds {H K : ℕ} (hK : 128 ≤ K) (hH : K ^ 32 ≤ H) :
    let N := smallOddHeadCutoff H K
    1 ≤ H ∧ 2 * K ≤ H ∧ 200 * H ≤ N * K ∧ N * K ≤ 201 * H ∧ N ≤ 10 * H := by
  let N := smallOddHeadCutoff H K
  change 1 ≤ H ∧ 2 * K ≤ H ∧ 200 * H ≤ N * K ∧ N * K ≤ 201 * H ∧ N ≤ 10 * H
  have hKpos : 0 < K := by omega
  have hdouble : 2 * K ≤ K ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  have hdoubleH : 2 * K ≤ H := hdouble.trans
    ((Nat.pow_le_pow_right hKpos (by decide : 2 ≤ (32 : ℕ))).trans hH)
  have hfloor : N * K ≤ 200 * H + K - 1 := Nat.div_mul_le_self _ _
  have hfloorSucc : 200 * H + K - 1 < K * (N + 1) :=
    Nat.lt_mul_div_succ _ hKpos
  have hsum : K * (N + 1) = N * K + K := by ring
  rw [hsum] at hfloorSucc
  have hN : 21 * N ≤ N * K := calc
    _ ≤ K * N := Nat.mul_le_mul_right _ (by omega)
    _ = _ := Nat.mul_comm _ _
  exact ⟨by omega, hdoubleH, by omega, by omega, by omega⟩

end PacketSmallRadical

end

section

namespace PacketSmallRadical

open Filter
open scoped Topology

/- A dyadic height parameter covering polynomial truncation heights. -/
set_option maxHeartbeats 2500000 in
def smallOddHeight (n : ℕ) : ℕ :=
  8 * Nat.log 2 (n + 2)

set_option maxHeartbeats 2500000 in
theorem smallOddHeight_ge {n : ℕ} (hn : 2 ≤ n) : 8 ≤ smallOddHeight n := by
  have hm : 1 ≤ Nat.log 2 (n + 2) :=
    Nat.le_log_of_pow_le (by decide) (by omega)
  simpa only [smallOddHeight, mul_one] using Nat.mul_le_mul_left 8 hm

set_option maxHeartbeats 2500000 in
theorem smallOddHeight_log_bounds {n : ℕ} (hn : 2 ≤ n) :
    Real.log (n : ℝ) ≤ (smallOddHeight n : ℝ) ∧
    (smallOddHeight n : ℝ) ≤ (16 / Real.log 2) * Real.log (n : ℝ) := by
  let m := Nat.log 2 (n + 2)
  have hm : 1 ≤ m := Nat.le_log_of_pow_le (by decide) (by omega)
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith only [hnR]
  have hLog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLog2le : Real.log 2 ≤ 1 := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hLower : (2 : ℝ)^m ≤ ((n + 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (show n + 2 ≠ 0 by omega)
  have hUpper : (n : ℝ) ≤ (2 : ℝ)^(m + 1) := by
    exact_mod_cast (show n ≤ (2 : ℕ)^(m + 1) from
      (show n ≤ n + 2 by omega).trans
        (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) (n + 2)).le)
  have hlogLower := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ)^m) hLower
  have hlogUpper := Real.log_le_log hnPos hUpper
  rw [Real.log_pow] at hlogLower hlogUpper
  rw [Nat.cast_add, Nat.cast_one] at hlogUpper
  have hTranslate : ((n + 2 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    push_cast
    linarith only [hnR]
  have hLogTranslate := Real.log_le_log (by positivity : (0 : ℝ) < ((n+2:ℕ):ℝ)) hTranslate
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hnPos.ne'] at hLogTranslate
  have hLogn2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hnR
  have hlogLower' : (m : ℝ) * Real.log 2 ≤ 2 * Real.log (n : ℝ) := by
    linarith only [hlogLower, hLogTranslate, hLogn2]
  have hlogUpper' : Real.log (n : ℝ) ≤ (m : ℝ) + 1 :=
    hlogUpper.trans (by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hLog2le (by positivity : 0 ≤ (m : ℝ) + 1))
  change Real.log (n : ℝ) ≤ ((8 * m : ℕ) : ℝ) ∧
    ((8 * m : ℕ) : ℝ) ≤ (16 / Real.log 2) * Real.log (n : ℝ)
  push_cast
  refine ⟨by linarith only [hlogUpper', hmR], ?_⟩
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hLog2).2
  nlinarith only [hlogLower']

set_option maxHeartbeats 2500000 in
theorem smallOddDegree_ge_rpow {H : ℕ} (hH : 0 < H) :
    (H : ℝ)^(1/32 : ℝ) ≤ 2 * (smallOddDegree H : ℝ) := by
  have hUpper : (H : ℝ) ≤ (2 * (smallOddDegree H : ℝ))^32 :=
    by exact_mod_cast (smallOddDegree_bounds hH).2.le
  calc
    _ ≤ ((2 * (smallOddDegree H : ℝ))^32)^(1/32 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hUpper (by norm_num)
    _ = (2 * (smallOddDegree H : ℝ))^((32 : ℝ) * (1/32 : ℝ)) :=
      (Real.rpow_natCast_mul (by positivity) 32 _).symm
    _ = _ := by rw [show (32 : ℝ) * (1/32 : ℝ) = 1 by norm_num, Real.rpow_one]

set_option maxHeartbeats 2500000 in
theorem smallOddHeight_tendsto : Tendsto (fun n : ℕ => (smallOddHeight n : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  exact (smallOddHeight_log_bounds hn).1

/- The disk width at the small odd conductor scale dominates the requested gap. -/
set_option maxHeartbeats 2500000 in
theorem smallOddGap_le_eventually {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,
      3000 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) ≤
        c * (smallOddDegree (smallOddHeight n) : ℝ) /
          ((smallOddHeight n : ℝ) * Real.log (smallOddHeight n : ℝ)) := by
  let C : ℝ := 16 / Real.log 2
  have hC : 0 < C := div_pos (by norm_num) (Real.log_pos (by norm_num))
  have hLittle := (isLittleO_log_rpow_rpow_atTop (2 : ℝ)
    (show (0 : ℝ) < 1/32 by norm_num)).bound
      (show 0 < c / (6000 * C) by positivity)
  filter_upwards [eventually_ge_atTop (2 : ℕ), smallOddHeight_tendsto.eventually hLittle]
    with n hn hSmall
  let H : ℝ := smallOddHeight n
  let K : ℝ := smallOddDegree (smallOddHeight n)
  let L := Real.log (n : ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hH1 : 1 < H := by
    change (1 : ℝ) < ((smallOddHeight n : ℕ) : ℝ)
    exact_mod_cast ((show (1 : ℕ) < 8 by decide).trans_le (smallOddHeight_ge hn))
  have hH : 0 < H := zero_lt_one.trans hH1
  have hLogH : 0 < Real.log H := Real.log_pos hH1
  have hLH : L ≤ H := (smallOddHeight_log_bounds hn).1
  have hHL : H ≤ C * L := (smallOddHeight_log_bounds hn).2
  have hLogLH : Real.log L ≤ Real.log H := Real.log_le_log hL hLH
  have hPow : H^(1/32 : ℝ) ≤ 2 * K :=
    smallOddDegree_ge_rpow ((by decide : 0 < (8 : ℕ)).trans_le (smallOddHeight_ge hn))
  have hSmall' : Real.log H ^ 2 ≤ c / (6000 * C) * H^(1/32 : ℝ) := by
    change ‖Real.log H ^ (2 : ℝ)‖ ≤ c / (6000 * C) * ‖H^(1/32 : ℝ)‖ at hSmall
    rwa [Real.rpow_ofNat, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg hH.le _)] at hSmall
  have hSaving : 3000 * C * Real.log H ^ 2 ≤ c * K := calc
    _ ≤ (3000 * C) * (c / (6000 * C) * H^(1/32 : ℝ)) :=
      mul_le_mul_of_nonneg_left hSmall' (by positivity)
    _ = c / 2 * H^(1/32 : ℝ) := by field_simp [hC.ne']; ring
    _ ≤ c / 2 * (2 * K) := mul_le_mul_of_nonneg_left hPow (by positivity)
    _ = _ := by ring
  change 3000 * Real.log L / L ≤ c * K / (H * Real.log H)
  apply (div_le_div_iff₀ hL (mul_pos hH hLogH)).2
  calc
    _ = Real.log L * (3000 * H * Real.log H) := by ring
    _ ≤ Real.log H * (3000 * H * Real.log H) :=
      mul_le_mul_of_nonneg_right hLogLH (by positivity)
    _ = (3000 * H) * Real.log H ^ 2 := by ring
    _ ≤ (3000 * (C * L)) * Real.log H ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hHL (by norm_num)) (sq_nonneg _)
    _ = (3000 * C * Real.log H ^ 2) * L := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hSaving hL.le

end PacketSmallRadical

end

section

namespace PacketSmallOddResidual

open Finset Filter
open PacketCanonicalDiscrepancy (cutoff)
open PacketResidualPrincipal (poleOddPart poleLog)
open PacketSmallRadical (smallOddHeight smallOddDegree)
open scoped Classical Topology

noncomputable section

set_option maxHeartbeats 2500000 in
def smallRadius (n : ℕ) : ℝ :=
  (smallOddDegree (smallOddHeight n) : ℝ) / (smallOddHeight n : ℝ)

/- Bounds on the canonical low-height strip. The primitive case is enough
once the Euler factors depending on the odd part have been accounted for. -/
set_option maxHeartbeats 2500000 in
def growthOnLowStrip (n B D : ℕ) (C : ℝ) (P : (q : ℕ) → DirichletCharacter ℂ q → Prop) : Prop :=
  ∀ (q : ℕ) [NeZero q], q ≤ cutoff n → poleOddPart q ≤ poleLog n ^ B →
    ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 → P q χ → ∀ s : ℂ,
      1-smallRadius n ≤ s.re → s.re ≤ 2 → |s.im| ≤ 4*(n : ℝ) →
      ‖χ.LFunction s‖ ≤ C*(smallOddHeight n : ℝ)^D

set_option maxHeartbeats 2500000 in
theorem growthOnLowStrip_of_primitive {n B D : ℕ} {C : ℝ}
    (hRadius : smallRadius n ≤ 1)
    (hGrowth : growthOnLowStrip n B D C (fun _ χ => χ.IsPrimitive)) :
    growthOnLowStrip n B (B+D) (2*C) (fun _ _ => True) := by
  intro q _ hq hOdd χ hχ _ s hlo hhi him
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hDiv := χ.conductor_dvd_level
  have hCond := (Nat.le_of_dvd (NeZero.pos q) hDiv).trans hq
  have hOddDiv : poleOddPart χ.conductor ∣ poleOddPart q :=
    Nat.ordCompl_dvd_ordCompl_of_dvd hDiv 2
  have hOddCond :=
    (Nat.le_of_dvd (show 0 < poleOddPart q from Nat.ordCompl_pos 2 (NeZero.ne q)) hOddDiv).trans hOdd
  have hL := hGrowth χ.conductor hCond hOddCond χ.primitiveCharacter
    (inducing_character_ne_one χ hχ) χ.primitiveCharacter_isPrimitive s hlo hhi him
  have hOddHeight : (poleOddPart q : ℝ) ≤ (smallOddHeight n : ℝ)^B := by
    have hLogHeight : poleLog n ≤ smallOddHeight n := by
      change Nat.log 2 (n+2) ≤ 8 * Nat.log 2 (n+2)
      omega
    exact_mod_cast hOdd.trans (Nat.pow_le_pow_left hLogHeight B)
  calc
    _ ≤ (2 * (poleOddPart q : ℝ)) * ‖χ.primitiveCharacter.LFunction s‖ :=
      norm_LFunction_le_primitive χ hχ (by linarith only [hlo,hRadius])
    _ ≤ (2 * (smallOddHeight n : ℝ)^B) * (C*(smallOddHeight n : ℝ)^D) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hOddHeight (by norm_num)) hL (norm_nonneg _)
        (by positivity)
    _ = _ := by rw [pow_add]; ring

end
end PacketSmallOddResidual

end

section

namespace PacketSmallOddResidual

open Filter Complex
open PacketCanonicalDiscrepancy (cutoff)
open PacketCorrectionPartition (shortHeight)
open PacketResidualPrincipal (poleOddPart poleLog)
open PacketSmallRadical
open scoped Topology

noncomputable section

set_option maxHeartbeats 2500000 in
theorem smallRadius_pos {n : ℕ} (hn : 2 ≤ n) : 0 < smallRadius n := by
  have hH : 0 < smallOddHeight n := (by decide : 0 < (8 : ℕ)).trans_le (smallOddHeight_ge hn)
  unfold smallRadius smallOddDegree
  exact div_pos (by positivity) (Nat.cast_pos.mpr hH)

set_option maxHeartbeats 2500000 in
theorem smallRadius_inv_le_height {n : ℕ} :
    1 / smallRadius n ≤ (smallOddHeight n : ℝ) := by
  have hK : (1 : ℝ) ≤ (smallOddDegree (smallOddHeight n) : ℝ) := by
    exact_mod_cast (show 1 ≤ smallOddDegree (smallOddHeight n) by
      unfold smallOddDegree
      exact Nat.one_le_pow _ _ (by decide))
  unfold smallRadius
  rw [div_div_eq_mul_div, one_mul]
  exact div_le_self (Nat.cast_nonneg _) hK

set_option maxHeartbeats 2500000 in
theorem smallRadius_eventually_le {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, smallRadius n ≤ a := by
  have hLarge := (tendsto_atTop.1 smallOddHeight_tendsto) ((1/a)^2)
  filter_upwards [eventually_ge_atTop (2 : ℕ), hLarge] with n hn hHlarge
  let H := smallOddHeight n
  let K := smallOddDegree H
  have hH : 0 < H := (by decide : 0 < (8 : ℕ)).trans_le (smallOddHeight_ge hn)
  have hHR : (0 : ℝ) < H := by exact_mod_cast hH
  have hk1 : 1 ≤ K := by
    unfold K smallOddDegree
    exact Nat.one_le_pow _ _ (by decide)
  have hk2 : K^2 ≤ H :=
    (pow_le_pow_right₀ hk1 (by decide : 2 ≤ 32)).trans (smallOddDegree_bounds hH).1
  have hk2R : (K : ℝ)^2 ≤ H := by exact_mod_cast hk2
  have hksqrt := (Real.le_sqrt (Nat.cast_nonneg K) hHR.le).mpr hk2R
  have hInversesqrt : 1/a ≤ √(H : ℝ) :=
    (Real.le_sqrt (by positivity) hHR.le).mpr hHlarge
  have haSqrt : 1 ≤ a*√(H : ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ ha).mp hInversesqrt
  change (K : ℝ)/(H : ℝ) ≤ a
  apply (div_le_iff₀ hHR).mpr
  calc
    _ ≤ √(H : ℝ) := hksqrt
    _ ≤ (a*√(H : ℝ))*√(H : ℝ) :=
      le_mul_of_one_le_left (Real.sqrt_nonneg _) haSqrt
    _ = a * (H : ℝ) := by rw [mul_assoc, ← sq, Real.sq_sqrt hHR.le]

set_option maxHeartbeats 2500000 in
theorem shortHeight_le_scale {n q : ℕ} (hn : 1024 ≤ n) (hq : 0 < q) :
    shortHeight n (cutoff n) q ≤ (n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 := zero_lt_one.trans_le hn1
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from hq)
  have hCut : (cutoff n : ℝ) ≤ (n : ℝ)^(2/5 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hn0.le _)
  have hnR : (1024 : ℝ) ≤ n := by exact_mod_cast hn
  have hSquare : (32 : ℝ)^2 ≤ (n : ℝ) := by
    calc
      (32 : ℝ)^2 = 1024 := by norm_num
      _ ≤ (n : ℝ) := hnR
  have hSqrt : (32 : ℝ) ≤ √(n : ℝ) :=
    (Real.le_sqrt (by norm_num) hn0.le).mpr hSquare
  unfold shortHeight
  calc
    _ ≤ 32*(n : ℝ)^(1/100 : ℝ)*(cutoff n : ℝ) := div_le_self (by positivity) hq1
    _ ≤ 32*(n : ℝ)^(1/100 : ℝ)*(n : ℝ)^(2/5 : ℝ) :=
      mul_le_mul_of_nonneg_left hCut (by positivity)
    _ = 32*(n : ℝ)^(1/100+2/5 : ℝ) := by rw [Real.rpow_add hn0, mul_assoc]
    _ ≤ 32 * √(n : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) (by norm_num)
    _ ≤ √(n : ℝ) * √(n : ℝ) := mul_le_mul_of_nonneg_right hSqrt (Real.sqrt_nonneg _)
    _ = _ := by rw [← sq, Real.sq_sqrt hn0.le]

/- The normalized disk evaluated in the character growth estimate stays
in the required real strip and height range. -/
set_option maxHeartbeats 2500000 in
theorem low_disk_geometry {n : ℕ} (hn : 1 ≤ n) {r t : ℝ}
    (hr : 0 < r) (hrSmall : r ≤ 1/8) (ht : |t| ≤ 2*(n : ℝ)) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) (15/16)) :
    1-r ≤ (OAI.Vg.V1a r t z).re ∧ (OAI.Vg.V1a r t z).re ≤ 2 ∧
      |(OAI.Vg.V1a r t z).im| ≤ 4*(n : ℝ) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hzNorm : ‖z‖ ≤ 15/16 := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using hz
  have hzRe := (Complex.abs_re_le_norm z).trans hzNorm
  have hzIm := (Complex.abs_im_le_norm z).trans hzNorm
  have hrRe : (OAI.Vg.V1a r t z).re = 1+2*r+3*r*z.re := by
    simp only [OAI.Vg.V1a,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,sub_zero]
    ring
  have hrIm : (OAI.Vg.V1a r t z).im = t+3*r*z.im := by
    simp only [OAI.Vg.V1a,Complex.add_im,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,one_mul,add_zero,zero_add]
  have hLow := mul_le_mul_of_nonneg_left (abs_le.mp hzRe).1 (by positivity : 0 ≤ 3*r)
  have hHigh := mul_le_mul_of_nonneg_left (abs_le.mp hzRe).2 (by positivity : 0 ≤ 3*r)
  have hImag := mul_le_mul_of_nonneg_left hzIm (by positivity : 0 ≤ 3*r)
  have habs := abs_add_le t (3*r*z.im)
  rw [abs_mul,abs_of_pos (by positivity : 0 < 3*r)] at habs
  rw [hrRe,hrIm]
  exact ⟨by linarith only [hLow,hr], by linarith only [hHigh,hrSmall],
    by linarith only [habs,hImag,ht,hrSmall,hnR]⟩

set_option maxHeartbeats 2500000 in
theorem normalized_growth_eventually (B D : ℕ) {C : ℝ} (hC : 0 < C)
    (hGrowth : ∀ᶠ n : ℕ in atTop, growthOnLowStrip n B D C (fun _ _ => True)) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop,
      1 ≤ A*Real.log (smallOddHeight n : ℝ) ∧
      ∀ (q : ℕ) [NeZero q], q ≤ cutoff n → poleOddPart q ≤ poleLog n ^ B →
        ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ t : ℝ, |t| ≤ 2*(n : ℝ) →
          ∀ z ∈ Metric.closedBall (0 : ℂ) (15/16),
            ‖OAI.Vg.V1w χ (smallRadius n) t z‖ ≤ Real.exp (A*Real.log (smallOddHeight n : ℝ)) := by
  obtain ⟨a,ha,_,hInverse⟩ := OAI.Vg.V1ks
  let A : ℝ := ((D+1 : ℕ) : ℝ) + 1 + max 0 (Real.log C)
  have hA1 : 1 ≤ A := by
    dsimp only [A]
    linarith only [Nat.cast_nonneg (α := ℝ) (D+1), le_max_left 0 (Real.log C)]
  refine ⟨A,zero_lt_one.trans_le hA1,?_⟩
  have hTlog := Real.tendsto_log_atTop.comp smallOddHeight_tendsto
  have hLog := (tendsto_atTop.1 hTlog) 1
  filter_upwards [eventually_ge_atTop (2 : ℕ), hGrowth, hLog,
    smallRadius_eventually_le ha, smallRadius_eventually_le (by norm_num : (0 : ℝ) < 1/8)]
    with n hn hL hgLog hrA hrSmall
  let H : ℝ := smallOddHeight n
  have hH : 0 < H := by
    change (0 : ℝ) < (smallOddHeight n : ℝ)
    exact_mod_cast ((show 0 < (8 : ℕ) by decide).trans_le (smallOddHeight_ge hn))
  have hLogH : 1 ≤ Real.log H := hgLog
  have hr := smallRadius_pos hn
  refine ⟨one_le_mul_of_one_le_of_one_le hA1 hLogH,?_⟩
  intro q _ hq hOdd χ hχ t ht z hz
  obtain ⟨hlo,hhi,him⟩ := low_disk_geometry (show 1 ≤ n by omega) hr hrSmall ht hz
  have hN := hL q hq hOdd χ hχ trivial (OAI.Vg.V1a (smallRadius n) t z) hlo hhi him
  have hInv := (hInverse (smallRadius n) hr hrA q χ t).trans (smallRadius_inv_le_height (n := n))
  have hCLog := le_max_right 0 (Real.log C)
  have hMax := le_max_left 0 (Real.log C)
  have hProd := le_mul_of_one_le_right hMax hLogH
  unfold OAI.Vg.V1w
  rw [div_eq_mul_inv,norm_mul]
  calc
    _ ≤ (C*H^D)*H := mul_le_mul hN hInv (norm_nonneg _) (by positivity)
    _ = C*H^(D+1) := by rw [pow_succ,mul_assoc]
    _ = Real.exp (Real.log C + ((D+1 : ℕ) : ℝ)*Real.log H) := by
      rw [Real.exp_add,Real.exp_log hC,Real.exp_nat_mul,Real.exp_log hH]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      dsimp only [A]
      nlinarith only [hCLog,hProd,hLogH]

end
end PacketSmallOddResidual

end

namespace PacketSmallOddResidual

open Goldbach
open PacketCanonicalDiscrepancy (cutoff)
open PacketCorrectionPartition (near)
open PacketResidualPrincipal (poleOddPart poleLog)

/- The analytic input is nonvanishing for primitive conductors that can occur
in the selected denominators, at the exact near-one zeros of the correction. -/
set_option maxHeartbeats 2500000 in
def noSmallNearZeros (n B : ℕ) : Prop :=
  ∀ (r : ℕ) [NeZero r], r ≤ cutoff n → poleOddPart r ≤ poleLog n ^ B →
    ∀ (χ : DirichletCharacter ℂ r), χ.IsPrimitive →
      ∀ z : ℂ, near n (cutoff n) r z → regularizedL χ z ≠ 0

end PacketSmallOddResidual

section

namespace PacketSmallOddResidual

open Filter Complex Goldbach
open PacketCanonicalDiscrepancy (cutoff)
open PacketCorrectionPartition (near realGap)
open PacketResidualPrincipal (poleOddPart poleLog)
open PacketSmallRadical (smallOddHeight smallOddDegree smallOddGap_le_eventually)
open scoped Topology

set_option maxHeartbeats 2500000 in
theorem eventually_no_nonquadratic_near_zeros (B D : ℕ) {C : ℝ} (hC : 0 < C)
    (hPrimitive : ∀ᶠ n : ℕ in atTop,
      growthOnLowStrip n B D C (fun _ χ => χ.IsPrimitive)) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (q : ℕ) [NeZero q], q ≤ cutoff n → poleOddPart q ≤ poleLog n ^ B →
        ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 → χ^2 ≠ 1 →
          ∀ z : ℂ, near n (cutoff n) q z → regularizedL χ z ≠ 0 := by
  have hGrowth : ∀ᶠ n : ℕ in atTop, growthOnLowStrip n B (B+D) (2*C) (fun _ _ => True) := by
    filter_upwards [hPrimitive, smallRadius_eventually_le (by norm_num : (0 : ℝ) < 1)] with n hp hr
    exact growthOnLowStrip_of_primitive hr hp
  obtain ⟨A,hA,hNorm⟩ := normalized_growth_eventually B (B+D) (by positivity) hGrowth
  obtain ⟨c,a,hc,ha,hStrip⟩ := aiF.awr
  have hGap := smallOddGap_le_eventually (div_pos hc hA)
  filter_upwards [hNorm, hGap, smallRadius_eventually_le ha,
    eventually_ge_atTop (1024 : ℕ)] with n hNorm hGap hrA hn
  intro q _ hq hOdd χ hχ hχ₂ z hz
  have hn2 : 2 ≤ n := by omega
  have hr := smallRadius_pos hn2
  have ht : |z.im| ≤ (n : ℝ) :=
    hz.1.le.trans (shortHeight_le_scale hn (NeZero.pos q))
  have ht₁ : |z.im| ≤ 2*(n : ℝ) := by linarith only [ht, Nat.cast_nonneg (α := ℝ) n]
  have ht₂ : |2*z.im| ≤ 2*(n : ℝ) := by
    rw [abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left ht (by norm_num)
  have hGap' : realGap n ≤ c*smallRadius n/(A*Real.log (smallOddHeight n : ℝ)) :=
    hGap.trans_eq (by simp only [smallRadius, div_eq_mul_inv, mul_inv_rev]; ring)
  have hzRe : 1 - c*smallRadius n/(A*Real.log (smallOddHeight n : ℝ)) ≤ z.re := by
    linarith only [hGap',hz.2]
  have hL := hStrip q χ hχ hχ₂ (smallRadius n) z.im (A*Real.log (smallOddHeight n : ℝ))
    z.re hr hrA hNorm.1 (hNorm.2 q hq hOdd χ hχ z.im ht₁)
    (hNorm.2 q hq hOdd (χ^2) hχ₂ (2*z.im) ht₂) hzRe
  have hzEq : (z.re : ℂ) + I*(z.im : ℂ) = z := by
    simpa only [mul_comm] using Complex.re_add_im z
  rw [hzEq] at hL
  simpa only [regularizedL,ite_eq_right hχ] using hL

set_option maxHeartbeats 2500000 in
theorem eventually_noSmallNearZeros_of_character_cases (B D : ℕ) {C : ℝ} (hC : 0 < C)
    (hGrowth : ∀ᶠ n : ℕ in atTop,
      growthOnLowStrip n B D C (fun _ χ => χ.IsPrimitive))
    (hReal : ∀ᶠ n : ℕ in atTop,
      ∀ (q : ℕ) [NeZero q], q ≤ cutoff n → poleOddPart q ≤ poleLog n ^ B →
        ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ^2 = 1 →
          ∀ z : ℂ, near n (cutoff n) q z → regularizedL χ z ≠ 0) :
    ∀ᶠ n : ℕ in atTop, noSmallNearZeros n B := by
  have hNon := eventually_no_nonquadratic_near_zeros B D hC hGrowth
  filter_upwards [hReal, hNon] with n hReal hNon
  intro q _ hq hOdd χ hPrim z hz
  by_cases hqdr : χ^2 = 1
  · exact hReal q hq hOdd χ hPrim hqdr z hz
  · have hχ : χ ≠ 1 := by
      intro h
      exact hqdr (by rw [h, one_pow])
    exact hNon q hq hOdd χ hχ hqdr z hz

end PacketSmallOddResidual

end

section

namespace PacketSmallRadical

set_option maxHeartbeats 2500000 in
theorem smallOddHeight_covers_strip {n : ℕ} (hn : 2 ≤ n) :
    4*n+2 ≤ 2^(smallOddHeight n) := by
  let u := Nat.log 2 (n+2)
  have hu : 1 ≤ u := Nat.le_log_of_pow_le (by decide) (by omega)
  have hUpper : n+2 ≤ (2 : ℕ)^(u+1) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) (n+2)).le
  change 4*n+2 ≤ 2^(8*u)
  calc
    _ ≤ 4*(n+2) := by omega
    _ ≤ 4 * (2 : ℕ)^(u+1) := Nat.mul_le_mul_left 4 hUpper
    _ = (2 : ℕ)^(2+(u+1)) := by
      simpa only [show (2 : ℕ)^2 = 4 by rfl] using (pow_add (2 : ℕ) 2 (u+1)).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

set_option maxHeartbeats 2500000 in
theorem smallOddModulus_le_height {n q : ℕ} (hn : 2 ≤ n) (hq : q ≤ n) :
    q ≤ 2^(smallOddHeight n) :=
  hq.trans ((show n ≤ 4*n+2 by omega).trans (smallOddHeight_covers_strip hn))

set_option maxHeartbeats 2500000 in
theorem smallOddNorm_le_height {n : ℕ} (hn : 2 ≤ n) {z : ℂ}
    (hRe₀ : 0 ≤ z.re) (hRe₁ : z.re ≤ 2) (hIm : |z.im| ≤ 4*(n : ℝ)) :
    ‖z‖ ≤ (2 : ℝ)^(smallOddHeight n) := by
  calc
    _ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    _ ≤ 2 + 4*(n : ℝ) := add_le_add (by rwa [abs_of_nonneg hRe₀]) hIm
    _ = ((4*n+2 : ℕ) : ℝ) := by push_cast; ring
    _ ≤ _ := by exact_mod_cast smallOddHeight_covers_strip hn

end PacketSmallRadical

end

section

/- Local check of the finite argument in the verified
Conjectures.Goldbach.DyadicCellShortPrimeFloor, declarations OAI.V2.V1np and OAI.V2.V1ad.
The eventual combined proof can call those declarations directly. -/

namespace PacketSmallRadical

open Finset
open scoped BigOperators

set_option maxHeartbeats 2500000 in
private lemma norm_shifted_sum_sub_sum (f : ℕ → ℂ) (hf : ∀ n,‖f n‖≤1) (N d : ℕ) :
    ‖(∑ n∈range N,f (n+d))-(∑ n∈range N,f n)‖≤2*d := by
  have he : (∑ n∈range N,f (n+d))-(∑ n∈range N,f n)=
      (∑ n∈range d,f (n+N))-(∑ n∈range d,f n) := by
    have h1 := sum_range_add f N d
    have h2 := sum_range_add f d N
    rw [Nat.add_comm d N] at h2
    have hh := h1.symm.trans h2
    simp_rw [Nat.add_comm] at hh ⊢
    linear_combination -hh
  rw [he]
  have h1 : ‖∑ n∈range d,f (n+N)‖≤d := by
    calc
      _ ≤ ∑ n∈range d,‖f (n+N)‖ := norm_sum_le _ _
      _ ≤ ∑ _n∈range d,(1:ℝ) := sum_le_sum (fun _ _ => hf _)
      _ = _ := by simp
  have h2 : ‖∑ n∈range d,f n‖≤d := by
    calc
      _ ≤ ∑ n∈range d,‖f n‖ := norm_sum_le _ _
      _ ≤ ∑ _n∈range d,(1:ℝ) := sum_le_sum (fun _ _ => hf _)
      _ = _ := by simp
  exact (norm_sub_le _ _).trans (by linarith)
set_option maxHeartbeats 2500000 in
theorem double_shift_average (f : ℕ → ℂ) (hf : ∀ n,‖f n‖≤1)
    (N M₁ M₂ : ℕ) (B : ℝ)
    (hB : ∀ n∈range N, ‖∑ a : Fin M₁,∑ b : Fin M₂,
      f (n+(a.val+1)*(b.val+1))‖≤B) :
    ((M₁*M₂:ℕ):ℝ)*‖∑ n∈range N,f n‖≤(N:ℝ)*B+2*((M₁*M₂:ℕ):ℝ)^2 := by
  let S := ∑ n∈range N,f n
  let T := ∑ a : Fin M₁,∑ b : Fin M₂,∑ n∈range N,f (n+(a.val+1)*(b.val+1))
  have he : T=∑ n∈range N,∑ a : Fin M₁,∑ b : Fin M₂,
      f (n+(a.val+1)*(b.val+1)) := by
    calc
      _ = ∑ a : Fin M₁,∑ n∈range N,∑ b : Fin M₂,f (n+(a.val+1)*(b.val+1)) := by
        apply sum_congr rfl
        intro a _
        rw [sum_comm]
      _ = _ := sum_comm
  have hT : ‖T‖≤(N:ℝ)*B := by
    rw [he]
    apply (norm_sum_le _ _).trans
    exact (sum_le_sum hB).trans_eq (by simp)
  have herror : ‖T-((M₁*M₂:ℕ):ℂ)*S‖≤2*((M₁*M₂:ℕ):ℝ)^2 := by
    have he' : T-((M₁*M₂:ℕ):ℂ)*S=
        ∑ a : Fin M₁,∑ b : Fin M₂,((∑ n∈range N,
          f (n+(a.val+1)*(b.val+1)))-S) := by
      simp only [T,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_mul]
      ring
    rw [he']
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (fun _ _ => norm_sum_le _ _)).trans
    calc
      _ ≤ ∑ _a : Fin M₁,∑ _b : Fin M₂,2*((M₁*M₂:ℕ):ℝ) := by
        apply sum_le_sum
        intro a _
        apply sum_le_sum
        intro b _
        have hh := norm_shifted_sum_sub_sum f hf N ((a.val+1)*(b.val+1))
        have hab : (a.val+1)*(b.val+1)≤M₁*M₂ := Nat.mul_le_mul (by omega) (by omega)
        exact hh.trans (by exact_mod_cast Nat.mul_le_mul_left 2 hab)
      _ = _ := by simp [pow_two]; ring
  calc
    _ = ‖((M₁*M₂:ℕ):ℂ)*S‖ := by rw [norm_mul,Complex.norm_natCast]
    _ = ‖T+(((M₁*M₂:ℕ):ℂ)*S-T)‖ := by congr 1; ring
    _ ≤ ‖T‖+‖((M₁*M₂:ℕ):ℂ)*S-T‖ := norm_add_le _ _
    _ = ‖T‖+‖T-((M₁*M₂:ℕ):ℂ)*S‖ := by rw [norm_sub_rev]
    _ ≤ _ := add_le_add hT herror

end PacketSmallRadical

end

section

open Finset

namespace PacketSmallRadical

set_option maxHeartbeats 2500000 in
def selectedDegrees (K : ℕ) : Finset (Fin K) :=
  univ.filter (fun j => 2*K ≤ 5*(j.val+1) ∧ 20*(j.val+1) ≤ 9*K)

set_option maxHeartbeats 2500000 in
theorem selectedDegrees_card {K : ℕ} (hK : 240 ≤ K) :
    K ≤ 24*(selectedDegrees K).card := by
  let S := Icc ((2*K+4)/5) ((9*K)/20)
  let f : ℕ → Fin K := fun d =>
    if h : d-1<K then ⟨d-1,h⟩ else ⟨0,by omega⟩
  have hf (d : ℕ) (hd : d ∈ S) : (f d).val + 1 = d := by
    have hbounds := mem_Icc.mp hd
    change (2*K+4)/5≤d ∧ d≤(9*K)/20 at hbounds
    have h : d-1 < K := by omega
    simp only [f, dite_eq_left h]
    omega
  have hmaps : Set.MapsTo f (S : Set ℕ) (selectedDegrees K : Set (Fin K)) := by
    intro d hd
    have hdS : d ∈ S := hd
    have hbounds := mem_Icc.mp hdS
    change (2*K+4)/5≤d ∧ d≤(9*K)/20 at hbounds
    change f d ∈ selectedDegrees K
    apply mem_filter.mpr
    rw [hf d hdS]
    exact ⟨mem_univ _, by omega⟩
  have hinj : (S : Set ℕ).InjOn f := by
    intro d hd d' hd' h
    calc
      d = (f d).val + 1 := (hf d hd).symm
      _ = (f d').val + 1 := congrArg (fun j : Fin K => j.val+1) h
      _ = d' := hf d' hd'
  have hcount := card_le_card_of_injOn f hmaps hinj
  have hcard : S.card = (9*K)/20 + 1 - ((2*K+4)/5) := Nat.card_Icc _ _
  omega

set_option maxHeartbeats 2500000 in
theorem selectedDegree_exponents {k K s r : ℕ} {j : Fin K}
    (hj : j ∈ selectedDegrees K) (hsK : s*K ≤ k) (hsk : 99*k ≤ 100*(s*K))
    (hKr : K ≤ r) (hr : r ≤ 2^(k/100)) :
    let d := j.val+1
    let qExponent := k-s*d+d.factorization 2
    let radiusExponent := k/100+s*d
    39*k ≤ 100*(s*d) ∧ 100*(s*d) ≤ 45*k ∧
      55*k ≤ 100*qExponent ∧ 100*qExponent ≤ 62*k ∧
      r*(2^s)^d ≤ 2^radiusExponent ∧ 100*radiusExponent ≤ 46*k := by
  dsimp only
  let d := j.val+1
  change 39*k≤100*(s*d) ∧ 100*(s*d)≤45*k ∧
    55*k≤100*(k-s*d+d.factorization 2) ∧ 100*(k-s*d+d.factorization 2)≤62*k ∧
    r*(2^s)^d ≤ 2^(k/100+s*d) ∧ 100*(k/100+s*d)≤46*k
  have hd : d ≤ K := j.isLt
  have hd0 : 0 < d := by dsimp only [d]; omega
  have hsel : 2*K ≤ 5*d ∧ 20*d ≤ 9*K := (mem_filter.mp hj).2
  have hsd : s*d ≤ k := (Nat.mul_le_mul_left s hd).trans hsK
  have hlow : 39*k ≤ 100*(s*d) := by
    have hmul := Nat.mul_le_mul_left s hsel.1
    rw [show s*(2*K)=2*(s*K) by ring, show s*(5*d)=5*(s*d) by ring] at hmul
    omega
  have hhi : 100*(s*d) ≤ 45*k := by
    have hmul := Nat.mul_le_mul_left s hsel.2
    rw [show s*(20*d)=20*(s*d) by ring, show s*(9*K)=9*(s*K) by ring] at hmul
    omega
  have hfac : d.factorization 2 ≤ k/100 :=
    (Nat.pow_le_pow_iff_right (by norm_num : 1 < (2:ℕ))).mp
      (((Nat.ordProj_le 2 hd0.ne').trans hd).trans (hKr.trans hr))
  refine ⟨hlow,hhi,by omega,by omega,?_,by omega⟩
  rw [← pow_mul, pow_add]
  exact Nat.mul_le_mul_right _ hr

set_option maxHeartbeats 2500000 in
theorem selectedDegree_rational_scales {k K s r : ℕ} {j : Fin K}
    (hk : 72 ≤ k) (hr0 : 0 < r) (hj : j ∈ selectedDegrees K)
    (hsK : s*K ≤ k) (hsk : 99*k ≤ 100*(s*K))
    (hKr : K ≤ r) (hr : r ≤ 2^(k/100)) {τ : ℝ}
    (hτ0 : 0≤τ) (hτ : τ ≤ 1/(2:ℝ)^(2*k)) :
    let d := j.val+1
    let q := 2^(k-s*d+d.factorization 2)
    let L := r*(2^s)^d
    2*L < q ∧ τ*(L:ℝ) ≤ 1/(8*(L:ℝ)) ∧
      (q:ℝ)/((2:ℝ)^(s*d))^2 + 1/(2:ℝ)^(s*d) ≤ 1/(2:ℝ)^(k/8) := by
  let d := j.val+1
  let e := k-s*d+d.factorization 2
  let b := k/100+s*d
  let L := r*(2^s)^d
  obtain ⟨hlow,hhi,hemin,hemax,hL,hb⟩ := selectedDegree_exponents hj hsK hsk hKr hr
  change 39*k≤100*(s*d) at hlow
  change 100*(s*d)≤45*k at hhi
  change 55*k≤100*e at hemin
  change 100*e≤62*k at hemax
  change L≤2^b at hL
  change 100*b≤46*k at hb
  change 2*L < 2^e ∧ τ*(L:ℝ) ≤ 1/(8*(L:ℝ)) ∧
    ((2^e:ℕ):ℝ)/((2:ℝ)^(s*d))^2 + 1/(2:ℝ)^(s*d) ≤ 1/(2:ℝ)^(k/8)
  have hLpos : 0 < L := by dsimp only [L]; positivity
  have hLposR : (0:ℝ)<L := by exact_mod_cast hLpos
  constructor
  · calc
      _ ≤ 2^(b+1) := by rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_right 2 hL
      _ < _ := Nat.pow_lt_pow_right (by norm_num) (by omega)
  constructor
  · have hL2 : 8*L^2 ≤ (2:ℕ)^(2*k) := calc
      _ ≤ 8*((2:ℕ)^b)^2 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hL 2)
      _ = (2:ℕ)^(3+2*b) := by rw [← pow_mul, pow_add]; ring_nf
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hL2R : (8:ℝ)*(L:ℝ)^2 ≤ (2:ℝ)^(2*k) := by exact_mod_cast hL2
    have ht := (le_div_iff₀ (by positivity : 0 < (2:ℝ)^(2*k))).mp hτ
    apply (le_div_iff₀ (by positivity : 0 < 8*(L:ℝ))).2
    calc
      _ = τ*((8:ℝ)*(L:ℝ)^2) := by ring
      _ ≤ τ*(2:ℝ)^(2*k) := mul_le_mul_of_nonneg_left hL2R hτ0
      _ ≤ _ := ht
  · have hend : e ≤ 2*(s*d) := by omega
    have hfactor : ((2:ℝ)^(s*d))^2 = (2:ℝ)^e*(2:ℝ)^(2*(s*d)-e) := by
      rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hend]
      ring_nf
    have hdiv : ((2^e:ℕ):ℝ)/((2:ℝ)^(s*d))^2 = 1/(2:ℝ)^(2*(s*d)-e) := by
      rw [hfactor]
      push_cast
      field_simp
    have hone : 1/(2:ℝ)^(2*(s*d)-e) ≤ 1/(2:ℝ)^(k/8+1) :=
      one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega))
    have htwo : 1/(2:ℝ)^(s*d) ≤ 1/(2:ℝ)^(k/8+1) :=
      one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega))
    rw [hdiv]
    calc
      _ ≤ 1/(2:ℝ)^(k/8+1) + 1/(2:ℝ)^(k/8+1) := add_le_add hone htwo
      _ = _ := by rw [pow_succ]; field_simp; ring

set_option maxHeartbeats 2500000 in
theorem selectedDegree_saving_exponent {k K s : ℕ}
    (hk : 72 ≤ k) (hK : 240 ≤ K) (hsK : s*K ≤ k) :
    (s:ℝ)*(K:ℝ)^2/1024 - ((selectedDegrees K).card:ℝ)*(k/8:ℕ) ≤
      -(k:ℝ)*(K:ℝ)/300 := by
  have hdiv : k ≤ 9*(k/8) := by omega
  have hdivR : (k:ℝ) ≤ 9*(k/8:ℕ) := by exact_mod_cast hdiv
  have hcard : (K:ℝ) ≤ 24*((selectedDegrees K).card:ℝ) := by
    exact_mod_cast selectedDegrees_card hK
  have hbudget : (s:ℝ)*(K:ℝ) ≤ k := by exact_mod_cast hsK
  have hscaled := mul_le_mul_of_nonneg_right hbudget (Nat.cast_nonneg (α:=ℝ) K)
  have hgain := mul_le_mul hdivR hcard (Nat.cast_nonneg (α:=ℝ) K)
    (show (0:ℝ)≤9*(k/8:ℕ) by positivity)
  nlinarith only [hscaled,hgain]


set_option maxHeartbeats 2500000 in
theorem selectedDegree_product_scaling {k K s : ℕ} (hk : 72≤k) (hK : 240≤K)
    (hsK : s*K≤k) {a W : ℝ} (ha : 0≤a)
    (hW : W ≤ a^K * (1/(2:ℝ)^(k/8))^(selectedDegrees K).card) :
    (((2^s:ℕ):ℝ))^((K:ℝ)^2/1024) * W ≤ a^K * (2:ℝ)^(-(k:ℝ)*(K:ℝ)/300) := by
  have hscale : (((2^s:ℕ):ℝ))^((K:ℝ)^2/1024) =
      (2:ℝ)^((s:ℝ)*(K:ℝ)^2/1024) := by
    push_cast
    have hs : ((2:ℝ)^s) = (2:ℝ)^(s:ℝ) := (Real.rpow_natCast _ _).symm
    rw [hs, ← Real.rpow_mul (by norm_num : 0≤(2:ℝ))]
    congr 1
    ring
  let N := (selectedDegrees K).card
  have hsmall : (1/(2:ℝ)^(k/8))^N = (2:ℝ)^(-((N:ℝ)*(k/8:ℕ))) := by
    rw [one_div, inv_pow, ← pow_mul, ← Real.rpow_natCast,
      ← Real.rpow_neg (by norm_num : 0≤(2:ℝ))]
    congr 2
    push_cast
    ring
  have hne : 0 < (2:ℝ) := by norm_num
  have hmargin := selectedDegree_saving_exponent hk hK hsK
  calc
    _ ≤ (((2^s:ℕ):ℝ))^((K:ℝ)^2/1024) * (a^K * (1/(2:ℝ)^(k/8))^N) :=
      mul_le_mul_of_nonneg_left hW (by positivity)
    _ = a^K * (2:ℝ)^((s:ℝ)*(K:ℝ)^2/1024 - (N:ℝ)*(k/8:ℕ)) := by
      rw [hscale,hsmall, sub_eq_add_neg, Real.rpow_add hne]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hmargin) (pow_nonneg ha K)


set_option maxHeartbeats 2500000 in
theorem postnikov_step_parameters {k K : ℕ} (hK : 240≤K) (hk : 1200*K^2≤k) :
    let s := 2*k/(2*K+1)
    8*K+2 ≤ s ∧ s*K≤k ∧ 99*k≤100*(s*K) ∧ (10*K+1)*K≤2^(k/100) := by
  dsimp only
  generalize hstep : 2*k/(2*K+1)=s
  have hKsq : K≤K^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right K (by omega)
  have hM : s*(2*K+1)≤2*k := by
    rw [← hstep]
    exact Nat.div_mul_le_self (2*k) (2*K+1)
  have hsmul : 2*(s*K)+s≤2*k := by
    rwa [Nat.mul_add,Nat.mul_one,show s*(2*K)=2*(s*K) by ring] at hM
  have hsK : s*K≤k := by omega
  have hs100 : 100*s≤k := by
    have h := Nat.mul_le_mul_left s (show 100≤K by omega)
    rw [Nat.mul_comm s 100] at h
    exact h.trans hsK
  have hd100 : 100*(2*K+1)≤k := by nlinarith only [hKsq,hk,hK]
  have hrem := Nat.mod_lt (2*k) (by omega : 0<2*K+1)
  have hq := Nat.mod_add_div (2*k) (2*K+1)
  rw [hstep] at hq
  have hnextRaw : 2*k < (2*K+1)*s+(2*K+1) := calc
    _ = Nat.mod (2*k) (2*K+1)+(2*K+1)*s := hq.symm
    _ < _ := by
      rw [Nat.add_comm ((2*K+1)*s) (2*K+1)]
      exact Nat.add_lt_add_right hrem _
  have hnext : 2*k < 2*(s*K)+s+(2*K+1) := by
    rwa [show (2*K+1)*s=2*(s*K)+s by ring] at hnextRaw
  refine ⟨?_,hsK,by omega,?_⟩
  · rw [← hstep]
    apply (Nat.le_div_iff_mul_le (by omega)).2
    nlinarith only [hk,hKsq,hK]
  · calc
      _ ≤ 12*K^2 := by nlinarith only [hKsq]
      _ ≤ k/100 := by omega
      _ ≤ _ := (show k/100 < (2:ℕ)^(k/100) from Nat.lt_two_pow_self).le


set_option maxHeartbeats 2500000 in
theorem dyadic_taylor_perturbation {k K s H N d : ℕ}
    (hK : 0<K) (hsK : s*K≤k) (hkH : k≤H) (hN : 200*H≤N*K)
    (hd : 2*K≤5*d) {stride base t : ℝ}
    (hstride : 0 ≤ stride) (hstride_upper : stride≤(2:ℝ)^(4*s))
    (hbase : (2:ℝ)^N≤base) (ht : |t| ≤ (2:ℝ)^H) :
    |t| * (stride/base)^d ≤ 1/(2:ℝ)^(2*k) := by
  have h4 : 4*s≤N := by
    by_contra! h
    have hmul := Nat.mul_lt_mul_of_pos_right h hK
    rw [show (4*s)*K=4*(s*K) by ring] at hmul
    omega
  have hdiff : (N-4*s)*K + 4*(s*K)=N*K := by
    calc
      _ = (N-4*s+4*s)*K := by ring
      _ = _ := by rw [Nat.sub_add_cancel h4]
  have hleft := Nat.mul_le_mul_left (N-4*s) hd
  rw [show (N-4*s)*(2*K)=2*((N-4*s)*K) by ring,
    show (N-4*s)*(5*d)=5*((N-4*s)*d) by ring] at hleft
  let e := (N-4*s)*d
  have he : 3*H≤e := by
    change 3*H ≤ (N-4*s)*d
    omega
  have hpos : 0<base := (by positivity : (0:ℝ)<(2:ℝ)^N).trans_le hbase
  have hratio : stride/base≤1/(2:ℝ)^(N-4*s) := calc
    _ ≤ (2:ℝ)^(4*s)/base := div_le_div_of_nonneg_right hstride_upper hpos.le
    _ ≤ (2:ℝ)^(4*s)/(2:ℝ)^N :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hbase
    _ = _ := by
      have hpow : (2:ℝ)^N=(2:ℝ)^(4*s)*(2:ℝ)^(N-4*s) := by
        rw [← pow_add, Nat.add_sub_cancel' h4]
      rw [hpow]
      field_simp
  calc
    _ ≤ (2:ℝ)^H*(1/(2:ℝ)^(N-4*s))^d :=
      mul_le_mul ht (pow_le_pow_left₀ (div_nonneg hstride hpos.le) hratio d)
        (by positivity) (by positivity)
    _ = 1/(2:ℝ)^(e-H) := by
      rw [div_pow, one_pow, ← pow_mul]
      change (2:ℝ)^H*(1/(2:ℝ)^e)=1/(2:ℝ)^(e-H)
      have hpow : (2:ℝ)^e=(2:ℝ)^H*(2:ℝ)^(e-H) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega : H≤e)]
      rw [hpow]
      field_simp
    _ ≤ _ := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))

end PacketSmallRadical

end

section

namespace PacketSmallRadical

open Finset Polynomial
open scoped BigOperators

set_option maxHeartbeats 2500000 in
noncomputable def logarithmTaylor (K : ℕ) (base stride : ℝ) : ℝ[X] :=
  C (Real.log base) - ∑ j ∈ Icc 1 K, C ((-stride/base)^j/(j:ℝ))*X^j

set_option maxHeartbeats 2500000 in
theorem logarithmTaylor_coeff {K j : ℕ} (hj0 : 0<j) (hjK : j≤K) (base stride : ℝ) :
    (logarithmTaylor K base stride).coeff j = -((-stride/base)^j/(j:ℝ)) := by
  unfold logarithmTaylor
  rw [coeff_sub,coeff_C,ite_eq_right hj0.ne',zero_sub,finsetSum_coeff]
  congr 1
  rw [Finset.sum_eq_single j]
  · rw [coeff_C_mul,coeff_X_pow_self,mul_one]
  · intro i _ hij
    rw [coeff_C_mul,coeff_X_pow,ite_eq_right hij.symm,mul_zero]
  · intro hnot
    exact False.elim (hnot (mem_Icc.mpr ⟨hj0,hjK⟩))

set_option maxHeartbeats 2500000 in
theorem logarithmTaylor_phase_perturbation {k K s H N : ℕ}
    (hK : 0<K) (hsK : s*K≤k) (hkH : k≤H) (hN : 200*H≤N*K)
    (P : ℝ[X]) (j : Fin K) (hj : j ∈ selectedDegrees K)
    {stride base t : ℝ} (hstride : 0 ≤ stride) (hstride_upper : stride≤(2:ℝ)^(4*s))
    (hbase : (2:ℝ)^N≤base) (ht : |t| ≤ (2:ℝ)^H) :
    |(P - C (t/(2*Real.pi))*logarithmTaylor K base stride).coeff (j.val+1)
      - P.coeff (j.val+1)| ≤ 1/(2:ℝ)^(2*k) := by
  let d := j.val+1
  have hd : 2*K≤5*d := (mem_filter.mp hj).2.1
  have hd0 : 0<d := by dsimp only [d]; omega
  have hdK : d≤K := j.isLt
  have hdR : (1:ℝ)≤d := by exact_mod_cast hd0
  have hbase0 : 0<base := (by positivity : (0:ℝ)<(2:ℝ)^N).trans_le hbase
  have hpi : (1:ℝ)≤2*Real.pi := by linarith [Real.pi_gt_three]
  have hphase := dyadic_taylor_perturbation hK hsK hkH hN hd hstride hstride_upper hbase ht
  change |(P - C (t/(2*Real.pi))*logarithmTaylor K base stride).coeff d - P.coeff d| ≤ _
  rw [coeff_sub,coeff_C_mul,logarithmTaylor_coeff hd0 hdK,
    sub_sub_cancel_left,abs_neg,abs_mul,abs_neg,abs_div,abs_div,abs_pow,neg_div,abs_neg,
    abs_of_nonneg (zero_le_one.trans hpi),abs_of_nonneg (zero_le_one.trans hdR),
    abs_of_nonneg (div_nonneg hstride hbase0.le)]
  exact (mul_le_mul
    (div_le_self (abs_nonneg _) hpi)
    (div_le_self (by positivity) hdR)
    (by positivity) (abs_nonneg _)).trans hphase


set_option maxHeartbeats 2500000 in
theorem polynomial_eval_double_shift {K : ℕ} (P : ℝ[X]) (hP : P.natDegree≤K) (u v : ℝ) :
    P.eval (u*v) = P.coeff 0 +
      ∑ j : Fin K, P.coeff (j.val+1) * u^(j.val+1) * v^(j.val+1) := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP),
    Finset.sum_range_succ', Fin.sum_univ_eq_sum_range
      (fun (j : ℕ) => P.coeff (j+1) * u^(j+1) * v^(j+1)) K]
  simp only [pow_zero,mul_one,mul_pow,mul_assoc,add_comm]

end PacketSmallRadical

end

section

/- The Taylor and exponential comparison uses the verified argument in
BinaryShiftThirteen, declarations Binary13.dD.aAb and Binary13.dD.axp.
The local statements expose the real phase and need only focused Mathlib. -/

namespace PacketSmallRadical

open Finset Polynomial
open scoped BigOperators

set_option maxHeartbeats 2500000 in
noncomputable def additivePhase (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((2*Real.pi*x:ℝ):ℂ))

set_option maxHeartbeats 2500000 in
theorem norm_additivePhase (x : ℝ) : ‖additivePhase x‖=1 := by
  exact Complex.norm_exp_I_mul_ofReal _

set_option maxHeartbeats 2500000 in
private theorem logarithmTaylor_eval (K : ℕ) (base stride w : ℝ) :
    (logarithmTaylor K base stride).eval w =
      Real.log base-∑ j∈range K,(-stride*w/base)^(j+1)/(j+1:ℝ) := by
  rw [logarithmTaylor,show Icc 1 K=Ico 1 (K+1) by
    ext j; simp only [mem_Icc,mem_Ico]; omega]
  simp only [eval_sub,eval_C,eval_finsetSum,eval_mul,eval_pow,eval_X,
    sum_Ico_eq_sum_range,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [show -stride*w/base=(-stride/base)*w by ring,mul_pow]
  ring

set_option maxHeartbeats 2500000 in
theorem logarithmTaylor_error (K : ℕ) {base stride w ρ : ℝ}
    (hbase : 0<base) (_hρ : 0≤ρ) (hhalf : ρ≤1/2) (hsmall : |stride*w/base| ≤ρ) :
    |Real.log (base+stride*w)-(logarithmTaylor K base stride).eval w|≤2*ρ^(K+1) := by
  let z : ℝ := -stride*w/base
  have hz : |z|≤ρ := by simpa only [z,neg_mul,neg_div,abs_neg] using hsmall
  have hzlt : |z|<1 := by linarith
  have hzpos : 0<1-z := by linarith [le_abs_self z]
  have hsum : base+stride*w=base*(1-z) := by dsimp only [z]; field_simp; ring
  have hlog : Real.log (base+stride*w)=Real.log base+Real.log (1-z) := by
    rw [hsum,Real.log_mul hbase.ne' hzpos.ne']
  rw [logarithmTaylor_eval,hlog]
  change |Real.log base+Real.log (1-z)-
      (Real.log base-∑ j∈range K,z^(j+1)/(j+1:ℝ))|≤_
  have he : Real.log base+Real.log (1-z)-
      (Real.log base-∑ j∈range K,z^(j+1)/(j+1:ℝ)) =
      (∑ j∈range K,z^(j+1)/(j+1:ℝ))+Real.log (1-z) := by ring
  rw [he]
  calc
    _ ≤ |z|^(K+1)/(1-|z|) := Real.abs_log_sub_add_sum_range_le hzlt K
    _ ≤ |z|^(K+1)/(1/2) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    _ = 2*|z|^(K+1) := by ring
    _ ≤ _ := by gcongr

set_option maxHeartbeats 2500000 in
private theorem norm_exp_sub_le (u v : ℝ) :
    ‖Complex.exp (Complex.I*(u:ℂ))-Complex.exp (Complex.I*(v:ℂ))‖ ≤ |u-v| := by
  have he : Complex.exp (Complex.I*(u:ℂ))-Complex.exp (Complex.I*(v:ℂ)) =
      Complex.exp (Complex.I*(v:ℂ))*(Complex.exp (Complex.I*((u-v:ℝ):ℂ))-1) := by
    rw [mul_sub,← Complex.exp_add,mul_one]
    congr 1
    congr 1
    push_cast
    ring
  rw [he,norm_mul,Complex.norm_exp_I_mul_ofReal,one_mul]
  simpa only [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x:=u-v)

set_option maxHeartbeats 2500000 in
theorem logarithmic_phase_error (P : ℝ[X]) (K : ℕ) (t : ℝ)
    {base stride w ρ : ℝ} (hbase : 0<base) (hρ : 0≤ρ) (hhalf : ρ≤1/2)
    (hsmall : |stride*w/base| ≤ ρ) :
    ‖additivePhase (P.eval w)*Complex.exp (Complex.I*((-t*Real.log (base+stride*w):ℝ):ℂ)) -
      additivePhase ((P-C (t/(2*Real.pi))*logarithmTaylor K base stride).eval w)‖ ≤
      2*|t| *ρ^(K+1) := by
  have hphase : additivePhase ((P-C (t/(2*Real.pi))*logarithmTaylor K base stride).eval w) =
      additivePhase (P.eval w)*Complex.exp
        (Complex.I*((-t*(logarithmTaylor K base stride).eval w:ℝ):ℂ)) := by
    simp only [additivePhase,eval_sub,eval_C_mul]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    have hpi : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    ring
  rw [hphase,← mul_sub,norm_mul,norm_additivePhase,one_mul]
  have hl := logarithmTaylor_error K hbase hρ hhalf hsmall
  calc
    _ ≤ |-t*Real.log (base+stride*w)-(-t*(logarithmTaylor K base stride).eval w)| :=
      norm_exp_sub_le _ _
    _ = |t| * |Real.log (base+stride*w)-(logarithmTaylor K base stride).eval w| := by
      rw [show -t*Real.log (base+stride*w)-(-t*(logarithmTaylor K base stride).eval w) =
        -t*(Real.log (base+stride*w)-(logarithmTaylor K base stride).eval w) by ring,
        abs_mul,abs_neg]
    _ ≤ |t| *(2*ρ^(K+1)) := mul_le_mul_of_nonneg_left hl (abs_nonneg t)
    _ = _ := by ring

set_option maxHeartbeats 2500000 in
theorem logarithmTaylor_natDegree (K : ℕ) (base stride : ℝ) :
    (logarithmTaylor K base stride).natDegree≤K := by
  unfold logarithmTaylor
  refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (mem_Icc.mp hj).2)

end PacketSmallRadical

end

section

namespace PacketSmallRadical

open Finset Polynomial
open scoped BigOperators

/- This expansion is `doubleWeylSum M M γ` in RationalKorobov after unfolding
the verified `OAI.V2.Vk`, `OAI.V2.V5`, and `OAI.V2.Vo`. -/
set_option maxHeartbeats 2500000 in
noncomputable def fourierDoubleSum {K : ℕ} (M : ℕ) (γ : Fin K → ℝ) : ℂ :=
  ∑ v : Fin M, ∑ u : Fin M, ∏ j : Fin K,
    fourier ((((u.val+1)^(j.val+1):ℕ):ℤ))
      ((γ j * ((((v.val+1)^(j.val+1):ℕ):ℤ):ℝ)):AddCircle (1:ℝ))

set_option maxHeartbeats 2500000 in
private theorem additivePhase_add (x y : ℝ) :
    additivePhase (x+y)=additivePhase x*additivePhase y := by
  simp only [additivePhase,← Complex.exp_add]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 2500000 in
private theorem additivePhase_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    additivePhase (∑ j ∈ s,f j)=∏ j ∈ s,additivePhase (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [additivePhase]
  | @insert j s hj hsum => rw [sum_insert hj,additivePhase_add,prod_insert hj,hsum]

set_option maxHeartbeats 2500000 in
theorem polynomial_phase_double_sum {K : ℕ} (M : ℕ) (P : ℝ[X])
    (hP : P.natDegree≤K) :
    (∑ v : Fin M,∑ u : Fin M,additivePhase (P.eval (((v.val+1)*(u.val+1):ℕ):ℝ))) =
      additivePhase (P.coeff 0)*fourierDoubleSum M (fun j : Fin K => P.coeff (j.val+1)) := by
  simp only [fourierDoubleSum,mul_sum]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro u _
  push_cast
  rw [mul_comm ((v.val:ℝ)+1),polynomial_eval_double_shift P hP,additivePhase_add,
    additivePhase_sum]
  congr 1
  apply prod_congr rfl
  intro j _
  simp only [additivePhase,fourier_coe_apply,Complex.ofReal_one,div_one]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 2500000 in
theorem norm_polynomial_phase_double_sum {K : ℕ} (M : ℕ) (P : ℝ[X])
    (hP : P.natDegree≤K) :
    ‖∑ v : Fin M,∑ u : Fin M,additivePhase (P.eval (((v.val+1)*(u.val+1):ℕ):ℝ))‖ =
      ‖fourierDoubleSum M (fun j : Fin K => P.coeff (j.val+1))‖ := by
  rw [polynomial_phase_double_sum M P hP,norm_mul,norm_additivePhase,one_mul]

end PacketSmallRadical

end

section

namespace PacketSmallRadical

open Finset Polynomial
open scoped BigOperators

set_option maxHeartbeats 2500000 in
noncomputable def twistedCharacterProgression {q : ℕ} (χ : DirichletCharacter ℂ q)
    (start stride : ℕ) (t : ℝ) (n : ℕ) : ℂ :=
  χ ((start+stride*n:ℕ):ZMod q)*
    Complex.exp (Complex.I*((-t*Real.log ((start+stride*n:ℕ):ℝ):ℝ):ℂ))

set_option maxHeartbeats 2500000 in
private theorem norm_double_sum_le_of_pointwise {M : ℕ} (F G : Fin M → Fin M → ℂ)
    (e : ℝ) (h : ∀ a b,‖F a b-G a b‖≤e) :
    ‖∑ a,∑ b,F a b‖≤(M:ℝ)^2*e+‖∑ a,∑ b,G a b‖ := by
  have hdiff : ‖(∑ a,∑ b,F a b)-(∑ a,∑ b,G a b)‖≤(M:ℝ)^2*e := by
    simp_rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ a,∑ b,‖F a b-G a b‖ :=
        (norm_sum_le _ _).trans (sum_le_sum (fun _ _ => norm_sum_le _ _))
      _ ≤ ∑ _a : Fin M,∑ _b : Fin M,e :=
        sum_le_sum (fun a _ => sum_le_sum (fun b _ => h a b))
      _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
  calc
    _ = ‖((∑ a,∑ b,F a b)-(∑ a,∑ b,G a b))+(∑ a,∑ b,G a b)‖ := by rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hdiff le_rfl)

/- A uniform bound for the normalized, logarithmically perturbed double Weyl sum
gives a character sum bound on a progression, with the two endpoints contributing
at most `2*M^2`. Only character values up to `M^2` past each index are used. -/
set_option maxHeartbeats 2500000 in
theorem norm_twistedCharacterProgression_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    (start stride N M K : ℕ) (t ρ E : ℝ) (hstart : 0 < start) (hM : 0<M)
    (hρ : 0≤ρ) (hhalf : ρ≤1/2) (hscale : (stride:ℝ)*(M:ℝ)^2/(start:ℝ)≤ρ)
    (hpoly : ∀ n∈range N, ∃ A : ℂ, ∃ P : ℝ[X], ‖A‖≤1 ∧ P.natDegree≤K ∧
      (∀ w : ℕ, w≤M^2 → χ ((start+stride*(n+w):ℕ):ZMod q)=
        A*additivePhase (P.eval w)) ∧
      ‖fourierDoubleSum M (fun j : Fin K =>
        (P-C (t/(2*Real.pi))*logarithmTaylor K ((start+stride*n:ℕ):ℝ) stride).coeff
          (j.val+1))‖ ≤ (M:ℝ)^2*E) :
    ‖∑ n∈range N,twistedCharacterProgression χ start stride t n‖ ≤
      (N:ℝ)*(E+2*|t| * ρ^(K+1))+2*(M:ℝ)^2 := by
  let f := twistedCharacterProgression χ start stride t
  let taylorError := 2*|t| * ρ^(K+1)
  have hf (n : ℕ) : ‖f n‖≤1 := by
    unfold f twistedCharacterProgression
    rw [norm_mul,Complex.norm_exp_I_mul_ofReal,mul_one]
    exact χ.norm_le_one _
  have hbound (n : ℕ) (hn : n∈range N) :
      ‖∑ a : Fin M,∑ b : Fin M,f (n+(a.val+1)*(b.val+1))‖ ≤
        (M:ℝ)^2*(E+taylorError) := by
    obtain ⟨A,P,hA,hP,hχ,hweyl⟩ := hpoly n hn
    let base : ℝ := ((start+stride*n:ℕ):ℝ)
    let Q := P-C (t/(2*Real.pi))*logarithmTaylor K base stride
    let G (a b : Fin M) := A*additivePhase (Q.eval (((a.val+1)*(b.val+1):ℕ):ℝ))
    have hstart' : (0:ℝ) < start := by exact_mod_cast hstart
    have hbase_lower : (start:ℝ)≤base := by
      dsimp only [base]
      exact_mod_cast (show start ≤ start+stride*n by omega)
    have hbase : 0<base := hstart'.trans_le hbase_lower
    have hQ : Q.natDegree≤K := by
      dsimp only [Q]
      exact (natDegree_sub_le _ _).trans (max_le hP
        ((natDegree_C_mul_le _ _).trans (logarithmTaylor_natDegree K base stride)))
    have hG : ‖∑ a,∑ b,G a b‖≤(M:ℝ)^2*E := by
      simp only [G,← mul_sum,norm_mul,norm_polynomial_phase_double_sum M Q hQ]
      exact (mul_le_of_le_one_left (norm_nonneg _) hA).trans hweyl
    have he (a b : Fin M) : ‖f (n+(a.val+1)*(b.val+1))-G a b‖≤taylorError := by
      let w := (a.val+1)*(b.val+1)
      have hw : w≤M^2 := by
        rw [pow_two]
        exact Nat.mul_le_mul (Nat.succ_le_of_lt a.isLt) (Nat.succ_le_of_lt b.isLt)
      have hw' : (w:ℝ)≤(M:ℝ)^2 := by exact_mod_cast hw
      have hsmall : |(stride:ℝ)*(w:ℝ)/base|≤ρ := by
        rw [abs_of_nonneg (by positivity)]
        calc
          _ ≤ (stride:ℝ)*(M:ℝ)^2/base :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw' (by positivity)) hbase.le
          _ ≤ (stride:ℝ)*(M:ℝ)^2/(start:ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hstart' hbase_lower
          _ ≤ _ := hscale
      have harg : ((start+stride*(n+w):ℕ):ℝ)=base+(stride:ℝ)*(w:ℝ) := by
        dsimp only [base]
        push_cast
        ring
      change ‖twistedCharacterProgression χ start stride t (n+w)-
        A*additivePhase (Q.eval w)‖≤taylorError
      rw [twistedCharacterProgression,hχ w hw,harg,mul_assoc,← mul_sub,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hA).trans
        (logarithmic_phase_error P K t hbase hρ hhalf hsmall)
    calc
      _ ≤ (M:ℝ)^2*taylorError+‖∑ a,∑ b,G a b‖ :=
        norm_double_sum_le_of_pointwise _ G _ he
      _ ≤ (M:ℝ)^2*taylorError+(M:ℝ)^2*E := add_le_add le_rfl hG
      _ = _ := by ring
  have havg := double_shift_average f hf N M M ((M:ℝ)^2*(E+taylorError)) hbound
  rw [Nat.cast_mul,← pow_two] at havg
  apply (mul_le_mul_iff_right₀ (by positivity : 0<(M:ℝ)^2)).mp
  exact havg.trans_eq (by ring)

end PacketSmallRadical

end

section

namespace PacketSmallRadical

open Finset Polynomial
open scoped BigOperators

set_option maxHeartbeats 2500000 in
theorem dyadic_progression_radius {k K s H N stride start : ℕ} {t : ℝ}
    (hK : 0<K) (hs : 1 ≤ s) (hsK : s*K≤k) (hkH : k≤H) (hN : 200*H≤N*K)
    (hstride : stride≤2^(2*s)) (hstart : (2:ℝ)^N ≤ start) (ht : |t|≤(2:ℝ)^H) :
    let ρ := (stride:ℝ)*((2^s:ℕ):ℝ)^2/(start:ℝ)
    0≤ρ ∧ ρ≤1/2 ∧ 2*|t| * ρ^(K+1)≤2/(2:ℝ)^(2*k) := by
  let shiftSize := (stride:ℝ)*((2^s:ℕ):ℝ)^2
  have hK' : K ≤ s*K := Nat.le_mul_of_pos_left _ (by omega)
  have hNd : 4*s+1≤N := by
    by_contra! h
    have hm := Nat.mul_lt_mul_of_pos_right h hK
    rw [Nat.add_mul,one_mul,Nat.mul_assoc] at hm
    omega
  have hstartPos : (0:ℝ) < start := (by positivity : (0:ℝ)<(2:ℝ)^N).trans_le hstart
  have hshift : shiftSize≤(2:ℝ)^(4*s) := by
    have hstride' : (stride:ℝ)≤(2:ℝ)^(2*s) := by exact_mod_cast hstride
    simp only [shiftSize,Nat.cast_pow,Nat.cast_ofNat,← pow_mul]
    calc
      _ ≤ (2:ℝ)^(2*s)*(2:ℝ)^(s*2) := mul_le_mul_of_nonneg_right hstride' (by positivity)
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hshiftPos : 0 ≤ shiftSize := by dsimp only [shiftSize]; positivity
  change 0 ≤ shiftSize/(start:ℝ) ∧ shiftSize/(start:ℝ)≤1/2 ∧ _
  refine ⟨div_nonneg hshiftPos hstartPos.le,(div_le_iff₀ hstartPos).mpr ?_,?_⟩
  · have hpow : (2:ℝ)^(4*s+1)≤(2:ℝ)^N := pow_le_pow_right₀ (by norm_num) hNd
    rw [pow_succ] at hpow
    linarith only [hpow.trans hstart,hshift]
  · have herr := dyadic_taylor_perturbation hK hsK hkH hN (by omega : 2*K≤5*(K+1))
      hshiftPos hshift hstart ht
    change 2*|t| * (shiftSize/(start:ℝ))^(K+1) ≤ _
    calc
      _ = 2*(|t| * (shiftSize/(start:ℝ))^(K+1)) := mul_assoc _ _ _
      _ ≤ 2*(1/(2:ℝ)^(2*k)) := mul_le_mul_of_nonneg_left herr (by norm_num)
      _ = _ := by ring

/- The dyadic choice of the step and lower endpoint makes the Taylor error at
most `2/2^(2*k)` for every length of the progression block. -/
set_option maxHeartbeats 2500000 in
theorem norm_dyadicTwistedCharacterProgression_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    {k K s H N start stride : ℕ} (length : ℕ) (t E : ℝ)
    (hK : 0<K) (hs : 1 ≤ s) (hsK : s*K≤k) (hkH : k≤H) (hN : 200*H≤N*K)
    (hstride : stride≤2^(2*s)) (hstart : (2:ℝ)^N ≤ start) (ht : |t|≤(2:ℝ)^H)
    (hpoly : ∀ n∈range length, ∃ A : ℂ, ∃ P : ℝ[X], ‖A‖≤1 ∧ P.natDegree≤K ∧
      (∀ w : ℕ, w≤(2^s)^2 → χ ((start+stride*(n+w):ℕ):ZMod q)=
        A*additivePhase (P.eval w)) ∧
      ‖fourierDoubleSum (2^s) (fun j : Fin K =>
        (P-C (t/(2*Real.pi))*logarithmTaylor K ((start+stride*n:ℕ):ℝ) stride).coeff
          (j.val+1))‖ ≤ ((2^s:ℕ):ℝ)^2*E) :
    ‖∑ n∈range length,twistedCharacterProgression χ start stride t n‖ ≤
      (length:ℝ)*(E+2/(2:ℝ)^(2*k))+2*((2^s:ℕ):ℝ)^2 := by
  let ρ := (stride:ℝ)*((2^s:ℕ):ℝ)^2/(start:ℝ)
  obtain ⟨hρ,hhalf,herror⟩ := dyadic_progression_radius hK hs hsK hkH hN hstride hstart ht
  have hstartPos : 0 < start := by
    exact_mod_cast ((by positivity : (0:ℝ)<(2:ℝ)^N).trans_le hstart)
  have hbound := norm_twistedCharacterProgression_le χ start stride length (2^s) K
    t ρ E hstartPos (by positivity) hρ hhalf le_rfl hpoly
  exact hbound.trans (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl herror) (by positivity)) le_rfl)

end PacketSmallRadical

end

section

/- The amplification argument below adapts the finite smoothing proof in
Conjectures.Goldbach.DyadicCellShortPrimeFloor, retaining the exact
per-coordinate collision counts before the small-coefficient estimates. -/

namespace PacketSmallRadical

open Finset OAI.V2
open scoped BigOperators Classical

set_option maxHeartbeats 2500000 in
noncomputable def doubleWeylSum {k : ℕ} (M N : ℕ) (γ : Fin k → ℝ) : ℂ :=
  ∑ b : Fin N, Vk k M (Vo γ (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))

set_option maxHeartbeats 2500000 in
noncomputable def collisionWeight {k : ℕ} (r M : ℕ) (γ : Fin k → ℝ) (j : Fin k) : ℝ :=
  ((Vn0 (r*M^(j.val+1)) (γ j) (2*V46 r M j)).card : ℝ) / (M:ℝ)^(j.val+1)

set_option maxHeartbeats 2500000 in
private theorem collision_pairs_le {ι : Type*} [Fintype ι] {k : ℕ}
    (f : ι → Fin k → ℤ) (L : Fin k → ℕ) (γ δ : Fin k → ℝ)
    (hdiff : ∀ x y j, |f x j-f y j|≤(L j:ℤ)) :
    ((univ.filter (fun xy : ι×ι => V65 δ
      (Vo γ (f xy.1)) (Vo γ (f xy.2)))).card:ℝ) ≤
        (V33 f 0:ℝ)*∏ j, ((Vn0 (L j) (γ j) (2*δ j)).card:ℝ) := by
  let W := Fintype.piFinset (fun j => Vn0 (L j) (γ j) (2*δ j))
  have hsub : univ.filter (fun xy : ι×ι => V65 δ
      (Vo γ (f xy.1)) (Vo γ (f xy.2))) ⊆
      univ.filter (fun xy : ι×ι => f xy.1-f xy.2∈W) := by
    intro xy hxy
    have hn := (mem_filter.mp hxy).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,Fintype.mem_piFinset.mpr ?_⟩
    intro j
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr (abs_le.mp (hdiff xy.1 xy.2 j)),?_⟩
    have hh := hn j
    simpa only [Vo,Pi.sub_apply,← AddCircle.coe_sub,
      ← mul_sub,← Int.cast_sub] using hh
  have hcount := (card_le_card hsub).trans (V1fv f W)
  rw [mul_comm]
  have hcard : ((univ.filter (fun xy : ι×ι => V65 δ
      (Vo γ (f xy.1)) (Vo γ (f xy.2)))).card:ℝ) ≤ (W.card:ℝ)*(V33 f 0:ℝ) := by
    exact_mod_cast hcount
  simpa only [W,Fintype.card_piFinset,Nat.cast_prod] using hcard

set_option maxHeartbeats 2500000 in
private theorem smoothing_moment_exact {k M : ℕ} (s : ℕ)
    (S : Finset (Fin k → ℤ)) (a : Fin M → ℂ) (γ δ : Fin k → ℝ)
    (ha : ∀ b,‖a b‖≤1) (hδ : ∀ j,0≤δ j) (hδhalf : ∀ j,δ j≤1/2)
    (hphase : ∀ m∈S,∀ j,2*Real.pi*|(m j:ℝ)| * δ j≤1) :
    (∏ j,δ j)^2*(∑ m∈S,
      ‖∑ b : Fin M,a b*V5 m
        (Vo γ (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖^(2*s)) ≤
      (∏ j,2*δ j)*(V8 s k M:ℝ)*
        ∏ j, ((Vn0 (s*M^(j.val+1)) (γ j) (2*δ j)).card:ℝ) := by
  let F : (Fin s → Fin M) → Fin k → ℤ := Vb k
  let A : (Fin s → Fin M) → ℂ := fun x => ∏ i,a (x i)
  let β : (Fin s → Fin M) → Fin k → AddCircle (1:ℝ) := fun x => Vo γ (F x)
  have hA (x : Fin s → Fin M) : ‖A x‖≤1 := by
    change ‖∏ i,a (x i)‖≤1
    rw [norm_prod]
    calc
      _ ≤ ∏ _i : Fin s,(1:ℝ) := prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => ha _)
      _ = 1 := by simp
  have hh := V1rg (univ : Finset (Fin s → Fin M)) S β A δ
    (fun x _ => hA x) hδ hδhalf hphase
  have hc := collision_pairs_le F (fun j => s*M^(j.val+1)) γ δ (fun x y j => V12m x y j)
  rw [← Vxr,Vm9] at hc
  have hV : 0≤∏ j,2*δ j := prod_nonneg (fun j _ => mul_nonneg (by norm_num) (hδ j))
  have hp := mul_le_mul_of_nonneg_left hc hV
  simp only [univ_product_univ] at hh
  have hs := hh.trans hp
  have he (m : Fin k → ℤ) :
      ‖∑ x : Fin s → Fin M,A x*V5 m (β x)‖^2 =
      ‖∑ b : Fin M,a b*V5 m
        (Vo γ (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖^(2*s) := by
    rw [show (∑ x : Fin s → Fin M,A x*V5 m (β x)) =
      (∑ b : Fin M,a b*V5 m
        (Vo γ (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ))))^s from
      (V1x5 s γ a m).symm]
    rw [norm_pow,← pow_mul,Nat.mul_comm s 2]
  simpa only [he,mul_assoc] using hs

set_option maxHeartbeats 2500000 in
private theorem amplification_exact (k M N r s : ℕ) (hr : 1≤r) (hs : 1 ≤ s)
    (γ δ : Fin k → ℝ) (hδ : ∀ j,0≤δ j) (hδhalf : ∀ j,δ j≤1/2)
    (hphase : ∀ j,2*Real.pi*((r*M^(j.val+1):ℕ):ℝ)*δ j≤1) :
    (∏ j,δ j)^2*‖doubleWeylSum M N γ‖^(2*r*s) ≤
      (N:ℝ)^((r-1)*(2*s))*(M:ℝ)^(r*(2*s-2))*
        (V8 r k M:ℝ)*(∏ j,2*δ j)*(V8 s k N:ℝ)*
          ∏ j, ((Vn0 (s*N^(j.val+1)) (γ j) (2*δ j)).card:ℝ) := by
  let α : Fin N → Fin k → AddCircle (1:ℝ) := fun b =>
    Vo γ (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ))
  let S := (univ : Finset (Fin r → Fin M)).image (Vb k)
  obtain ⟨ε,hε,hd⟩ := V1vh (univ : Finset (Fin N)) k M r s hr hs α
  have hm := smoothing_moment_exact s S ε γ δ (fun b => (hε b).le) hδ hδhalf (by
    intro m hm j
    obtain ⟨x,_,rfl⟩ := mem_image.mp hm
    have hx : |(Vb k x j:ℝ)|≤((r*M^(j.val+1):ℕ):ℝ) := by
      rw [abs_of_nonneg (by exact_mod_cast Vcc x j)]
      exact_mod_cast Vf5 x j
    have hpi : 0≤2*Real.pi*δ j := mul_nonneg (by positivity) (hδ j)
    nlinarith [mul_le_mul_of_nonneg_left hx hpi,hphase j])
  let C := (N:ℝ)^((r-1)*(2*s))*(M:ℝ)^(r*(2*s-2))*(V8 r k M:ℝ)
  have hC : 0≤C := by dsimp only [C]; positivity
  have hd' :
      ‖doubleWeylSum M N γ‖^(2*r*s) ≤
        C*∑ m∈S,‖∑ b : Fin N,ε b*V5 m (α b)‖^(2*s) := by
    simpa only [doubleWeylSum, card_univ,Fintype.card_fin,C,S] using hd
  calc
    _ ≤ (∏ j,δ j)^2*(C*∑ m∈S,
          ‖∑ b : Fin N,ε b*V5 m (α b)‖^(2*s)) :=
      mul_le_mul_of_nonneg_left hd' (sq_nonneg _)
    _ = C*((∏ j,δ j)^2*∑ m∈S,
          ‖∑ b : Fin N,ε b*V5 m (α b)‖^(2*s)) := by ring
    _ ≤ C*((∏ j,2*δ j)*(V8 s k N:ℝ)*
          ∏ j, ((Vn0 (s*N^(j.val+1)) (γ j) (2*δ j)).card:ℝ)) :=
      mul_le_mul_of_nonneg_left hm hC
    _ = _ := by dsimp only [C]; ring

set_option maxHeartbeats 2500000 in
private theorem double_moment_exact_unnormalized (k M N r s : ℕ)
    (hr : 1≤r) (hs : 1 ≤ s) (hM : 1≤M) (γ : Fin k → ℝ) :
    ‖doubleWeylSum M N γ‖^(2*r*s) ≤
      (32*(r:ℝ))^k*(M:ℝ)^(∑ j : Fin k, (j.val+1))*
        (N:ℝ)^((r-1)*(2*s))*(M:ℝ)^(r*(2*s-2))*
          (V8 r k M:ℝ)*(V8 s k N:ℝ)*
            ∏ j, ((Vn0 (s*N^(j.val+1)) (γ j) (2*V46 r M j)).card:ℝ) := by
  let δ : Fin k → ℝ := V46 r M
  let P := ∏ j,δ j
  let Q := (16*(r:ℝ))^k*(M:ℝ)^(∑ j : Fin k, (j.val+1))
  let C := (N:ℝ)^((r-1)*(2*s))*(M:ℝ)^(r*(2*s-2))*(V8 r k M:ℝ)
  let U := (V8 s k N:ℝ)*∏ j, ((Vn0 (s*N^(j.val+1)) (γ j) (2*δ j)).card:ℝ)
  have hP : 0<P := prod_pos (fun j _ => Vxt hr hM j)
  have hPQ : P*Q=1 := V1de hr hM
  have hQ : 0≤Q := by dsimp only [Q]; positivity
  have htwo : (∏ j : Fin k,2*δ j)=(2:ℝ)^k*P := by
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  have hd := amplification_exact k M N r s hr hs γ δ
    (fun j => (Vxt hr hM j).le)
    (fun j => (V1ir hr hM j).trans (by norm_num))
    (fun j => V1is hr hM j)
  have hscaled : P^2*‖doubleWeylSum M N γ‖^(2*r*s) ≤ C*((2:ℝ)^k*P)*U := by
    convert hd using 1
    dsimp only [C,U]
    rw [htwo]
    ring
  have hcancel : P*‖doubleWeylSum M N γ‖^(2*r*s) ≤ C*(2:ℝ)^k*U := by
    apply (mul_le_mul_iff_right₀ hP).mp
    convert hscaled using 1 <;> ring
  have hmul := mul_le_mul_of_nonneg_left hcancel hQ
  have hpw : (16*(r:ℝ))^k*(2:ℝ)^k=(32*(r:ℝ))^k := by
    rw [← mul_pow]
    congr 1
    ring
  calc
    _ = Q*(P*‖doubleWeylSum M N γ‖^(2*r*s)) := by
      rw [← mul_assoc,mul_comm Q P,hPQ,one_mul]
    _ ≤ Q*(C*(2:ℝ)^k*U) := hmul
    _ = ((16*(r:ℝ))^k*(2:ℝ)^k)*(M:ℝ)^(∑ j : Fin k, (j.val+1))*C*U := by
      dsimp only [Q]
      ring
    _ = _ := by rw [hpw]; dsimp only [C,U,δ]; ring

set_option maxHeartbeats 2500000 in
private theorem double_moment_exact_of_mean_value {k r M : ℕ}
    (hr : 1≤r) (hM : 1≤M) (γ : Fin k → ℝ) {C ε : ℝ}
    (hJ : (V8 r k M:ℝ) ≤
      C*(M:ℝ)^(2*(r:ℝ)-((∑ j : Fin k,(j.val+1):ℕ):ℝ)+ε)) :
    ‖doubleWeylSum M M γ‖^(2*r*r) ≤
      (32*(r:ℝ))^k*C^2*(M:ℝ)^(4*(r:ℝ)^2+2*ε)*
        ∏ j, collisionWeight r M γ j := by
  let K := ∑ j : Fin k,(j.val+1)
  let e : ℝ := 2*(r:ℝ)-(K:ℝ)+ε
  let W := ∏ j, collisionWeight r M γ j
  have hM0 : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have hW0 : 0≤W := prod_nonneg (fun j _ => by unfold collisionWeight; positivity)
  have hweights :
      (∏ j, ((Vn0 (r*M^(j.val+1)) (γ j) (2*V46 r M j)).card:ℝ)) = (M:ℝ)^K*W := by
    dsimp only [K,W,collisionWeight]
    rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    exact prod_congr rfl (fun j _ => by field_simp)
  have hJ2 : (V8 r k M:ℝ)^2≤(C*(M:ℝ)^e)^2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hJ 2
  have hbase := double_moment_exact_unnormalized k M M r r hr hr hM γ
  have hbound :
      ‖doubleWeylSum M M γ‖^(2*r*r) ≤
      (32*(r:ℝ))^k*(M:ℝ)^K*(M:ℝ)^((r-1)*(2*r))*(M:ℝ)^(r*(2*r-2))*
        (C*(M:ℝ)^e)^2*((M:ℝ)^K*W) := by
    apply hbase.trans
    rw [hweights]
    calc
      _ = (32*(r:ℝ))^k*(M:ℝ)^K*(M:ℝ)^((r-1)*(2*r))*(M:ℝ)^(r*(2*r-2))*
          (V8 r k M:ℝ)^2*((M:ℝ)^K*W) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hJ2 (by positivity))
        (mul_nonneg (by positivity) hW0)
  apply hbound.trans_eq
  have hr2 : 2≤2*r := by omega
  have hexp : (K:ℝ)+(((r-1)*(2*r):ℕ):ℝ)+((r*(2*r-2):ℕ):ℝ)+2*e+(K:ℝ) =
      4*(r:ℝ)^2+2*ε := by
    dsimp only [e]
    push_cast [Nat.cast_sub hr,Nat.cast_sub hr2]
    ring
  calc
    _ = (32*(r:ℝ))^k*C^2*
        ((M:ℝ)^K*(M:ℝ)^((r-1)*(2*r))*(M:ℝ)^(r*(2*r-2))*
          ((M:ℝ)^e)^2*(M:ℝ)^K)*W := by ring
    _ = (32*(r:ℝ))^k*C^2*(M:ℝ)^(4*(r:ℝ)^2+2*ε)*W := by
      rw [← Real.rpow_natCast (M:ℝ) K,← Real.rpow_natCast (M:ℝ) ((r-1)*(2*r)),
        ← Real.rpow_natCast (M:ℝ) (r*(2*r-2)),← Real.rpow_natCast ((M:ℝ)^e) 2,
        ← Real.rpow_mul hM0.le]
      rw [← Real.rpow_add hM0,← Real.rpow_add hM0,← Real.rpow_add hM0,
        ← Real.rpow_add hM0]
      norm_num only [Nat.cast_ofNat]
      rw [show (K:ℝ)+(((r-1)*(2*r):ℕ):ℝ)+((r*(2*r-2):ℕ):ℝ)+e*2+(K:ℝ) =
          4*(r:ℝ)^2+2*ε by nlinarith only [hexp]]

set_option maxHeartbeats 2500000 in
theorem double_moment_exact :
    ∃ R₀ : ℕ, ∀ k : ℕ, 2≤k →
      ∀ M : ℕ, 1≤M → ∀ γ : Fin k → ℝ,
      ‖doubleWeylSum M M γ‖^(2*Vp k*Vp k) ≤
        (32*(Vp k:ℝ))^k*(R₀+k+32:ℝ)^(512*k^4)*
          (M:ℝ)^(4*(Vp k:ℝ)^2+(k:ℝ)^2/1024)*
            ∏ j, collisionWeight (Vp k) M γ j := by
  obtain ⟨R₀,hR⟩ := V17g
  refine ⟨R₀,?_⟩
  intro k hk M hM γ
  have hJ := hR k hk M hM
  rw [← V17r (by omega : 0<k)] at hJ
  have h := double_moment_exact_of_mean_value (V8v hk) hM γ
    (C := (R₀+k+32:ℝ)^(256*k^4)) (ε := (k:ℝ)^2/2048) hJ
  convert h using 1
  have he : 2*((k:ℝ)^2/2048)=(k:ℝ)^2/1024 := by ring
  rw [he,← pow_mul,show (256*k^4)*2=512*k^4 by omega]


set_option maxHeartbeats 2500000 in
theorem doubleWeylSum_le_of_collision_weights :
    ∃ R₀ : ℕ, ∀ k : ℕ, 2≤k →
      ∀ M : ℕ, 1≤M → ∀ γ : Fin k → ℝ, ∀ d : ℝ,
      (M:ℝ)^((k:ℝ)^2/1024) * (∏ j, collisionWeight (Vp k) M γ j) ≤
        (V3s k (Vp k))^k * (2:ℝ)^d →
      ‖doubleWeylSum M M γ‖/(M:ℝ)^2 ≤
        (R₀+k+32:ℝ)^6 * (2:ℝ)^(d/((2*Vp k*Vp k:ℕ):ℝ)) := by
  obtain ⟨R₀,hmoment⟩ := double_moment_exact
  refine ⟨R₀,?_⟩
  intro k hk M hM γ d hweight
  let r := Vp k
  let p := 2*r*r
  let A := (32*(r:ℝ))^k * (R₀+k+32:ℝ)^(512*k^4)
  let D := (V3s k r)^k
  have hp : 0<p := by
    dsimp only [p]
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) (V8v hk)) (V8v hk)
  have hM0 : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have hA : 0≤A := by dsimp only [A]; positivity
  have hD : 0≤D := pow_nonneg (Vsi k r).le k
  have hsplit : (M:ℝ)^(4*(r:ℝ)^2+(k:ℝ)^2/1024) =
      (M:ℝ)^(2*p)*(M:ℝ)^((k:ℝ)^2/1024) := by
    have hexp : 4*(r:ℝ)^2 = ((2*p:ℕ):ℝ) := by
      dsimp only [p]
      push_cast
      ring
    rw [Real.rpow_add hM0, hexp, Real.rpow_natCast]
  have hb : ‖doubleWeylSum M M γ‖^p ≤ (A*D)*(M:ℝ)^(2*p)*(2:ℝ)^d := by
    have h := hmoment k hk M hM γ
    change ‖doubleWeylSum M M γ‖^p ≤
      A*(M:ℝ)^(4*(r:ℝ)^2+(k:ℝ)^2/1024)*(∏ j, collisionWeight r M γ j) at h
    rw [hsplit] at h
    apply h.trans
    calc
      _ = (A*(M:ℝ)^(2*p))*((M:ℝ)^((k:ℝ)^2/1024) *
          (∏ j, collisionWeight r M γ j)) := by ring
      _ ≤ (A*(M:ℝ)^(2*p))*(D*(2:ℝ)^d) :=
        mul_le_mul_of_nonneg_left hweight (by positivity)
      _ = _ := by ring
  have hroot := V1yb hp (norm_nonneg _) (mul_nonneg hA hD) hM0
    (by norm_num : (0:ℝ)<2) hb
  exact hroot.trans (mul_le_mul_of_nonneg_right (Vqe hk R₀) (by positivity))

end PacketSmallRadical

end

section

open Finset

namespace PacketSmallRadical

set_option maxHeartbeats 2500000 in
theorem rationalCount
    (S : Finset ℤ) (L : ℕ) (q a : ℤ) (hq : 2 * (L : ℤ) < q)
    (hcop : IsCoprime q a) (γ δ τ : ℝ) (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    (hγ : |γ - (a : ℝ) / q| ≤ τ)
    (hS : ∀ b ∈ S, |b| ≤ (L : ℤ) ∧ ‖((γ * (b : ℝ) : ℝ) : UnitAddCircle)‖ ≤ δ) :
    (S.card : ℝ) ≤ 2 * (q : ℝ) * (δ + τ * (L : ℝ)) + 1 := by
  have hqZ : 0 < q := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hqZ
  let C : ℝ := (q : ℝ) * (δ + τ * (L : ℝ))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let f : ℤ → ℤ := fun b => a * b - q * round (γ * (b : ℝ))
  have hmaps : Set.MapsTo f (S : Set ℤ) (Icc (-⌊C⌋) ⌊C⌋ : Finset ℤ) := by
    intro b hb
    have hbS : b ∈ S := hb
    obtain ⟨hbL, hbδ⟩ := hS b hbS
    have hbR : |(b : ℝ)| ≤ L := by exact_mod_cast hbL
    have heq : (f b : ℝ) = (q : ℝ) * (((a : ℝ) / q) * b - (round (γ * (b : ℝ)) : ℝ)) := by
      simp only [f, Int.cast_sub, Int.cast_mul]
      field_simp
    have hdiff : |((a : ℝ) / q - γ) * (b : ℝ)| ≤ τ * (L : ℝ) := by
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul hγ hbR (abs_nonneg _) hτ
    have hround : |γ * (b : ℝ) - (round (γ * (b : ℝ)) : ℝ)| ≤ δ := by
      rwa [UnitAddCircle.norm_eq] at hbδ
    have hsmall : |(f b : ℝ)| ≤ C := by
      rw [heq, abs_mul, abs_of_pos hqR]
      apply mul_le_mul_of_nonneg_left _ hqR.le
      calc
        _ = |(γ * (b : ℝ) - (round (γ * (b : ℝ)) : ℝ)) + ((a : ℝ) / q - γ) * b| := by
          congr 1
          ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add hround hdiff)
    have habs : (|f b| : ℤ) ≤ ⌊C⌋ := Int.le_floor.mpr (by exact_mod_cast hsmall)
    change f b ∈ Icc (-⌊C⌋) ⌊C⌋
    exact mem_Icc.mpr (abs_le.mp habs)
  have hinj : (S : Set ℤ).InjOn f := by
    intro b hb c hc he
    have hbS : b ∈ S := hb
    have hcS : c ∈ S := hc
    have hbc : |b-c| ≤ 2*(L:ℤ) := by
      calc
        _ ≤ |b| + |c| := abs_sub _ _
        _ ≤ _ := by linarith [(hS b hbS).1, (hS c hcS).1]
    have hd : q ∣ b-c := hcop.dvd_of_dvd_mul_left (by
      refine ⟨round (γ * (b : ℝ)) - round (γ * (c : ℝ)), ?_⟩
      dsimp only [f] at he
      linear_combination he)
    by_cases hnonneg : 0 ≤ b-c
    · exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_nonneg_of_lt hnonneg (by
        rw [abs_of_nonneg hnonneg] at hbc
        exact hbc.trans_lt hq) hd)
    · have hnonneg' : 0 ≤ c-b := by omega
      have hbc' : c-b ≤ 2*(L:ℤ) := by
        rw [abs_sub_comm, abs_of_nonneg hnonneg'] at hbc
        exact hbc
      have hd' : q ∣ c-b := by simpa only [neg_sub] using dvd_neg.mpr hd
      exact (sub_eq_zero.mp
        (Int.eq_zero_of_dvd_of_nonneg_of_lt hnonneg' (hbc'.trans_lt hq) hd')).symm
  have hs := card_le_card_of_injOn f hmaps hinj
  have hfloor : 0 ≤ ⌊C⌋ := Int.floor_nonneg.mpr hC
  have hcard : ((Icc (-⌊C⌋) ⌊C⌋).card : ℤ) = 2*⌊C⌋+1 := by
    rw [Int.card_Icc_of_le _ _ (by omega)]
    ring
  have hcardR : ((Icc (-⌊C⌋) ⌊C⌋).card : ℝ) = 2*(⌊C⌋ : ℤ)+1 := by exact_mod_cast hcard
  have hsR : (S.card : ℝ) ≤ (Icc (-⌊C⌋) ⌊C⌋).card := by exact_mod_cast hs
  rw [hcardR] at hsR
  linarith only [hsR, Int.floor_le C]

end PacketSmallRadical

end

section

namespace PacketSmallRadical

open Finset OAI.V2
open scoped BigOperators Classical

set_option maxHeartbeats 2500000 in
theorem collisionWeight_le_of_rational_approximation {k r M : ℕ} (hr : 1≤r) (hM : 1≤M)
    (γ : Fin k → ℝ) (j : Fin k) (a q : ℤ)
    (hq : 2 * ((r*M^(j.val+1):ℕ):ℤ) < q) (hcop : IsCoprime q a)
    {τ : ℝ} (hτ : 0≤τ) (happrox : |γ j - (a:ℝ)/q| ≤ τ) :
    collisionWeight r M γ j ≤
      (2*(q:ℝ)*(2*V46 r M j + τ*((r*M^(j.val+1):ℕ):ℝ))+1)/(M:ℝ)^(j.val+1) := by
  let L : ℕ := r*M^(j.val+1)
  let δ := 2*V46 r M j
  have hδ : 0≤δ := mul_nonneg (by norm_num) (Vxt hr hM j).le
  have hcount := rationalCount (Vn0 L (γ j) δ) L q a hq hcop (γ j) δ τ
    hδ hτ happrox (by
      intro b hb
      obtain ⟨hL,hcircle⟩ := mem_filter.mp hb
      exact ⟨abs_le.mpr (mem_Icc.mp hL),hcircle⟩)
  unfold collisionWeight
  exact div_le_div_of_nonneg_right hcount (by positivity)

set_option maxHeartbeats 2500000 in
theorem collisionWeight_le_trivial {k r M : ℕ} (hM : 1≤M)
    (γ : Fin k → ℝ) (j : Fin k) :
    collisionWeight r M γ j ≤ 2*(r:ℝ)+1 := by
  have hpow : (1:ℝ)≤(M:ℝ)^(j.val+1) :=
    one_le_pow₀ (by exact_mod_cast hM)
  have hpos : (0:ℝ)<(M:ℝ)^(j.val+1) := by linarith
  unfold collisionWeight
  apply (div_le_iff₀ hpos).2
  calc
    _ ≤ 2*((r*M^(j.val+1):ℕ):ℝ)+1 := V1a9 _ _ _
    _ ≤ _ := by push_cast; nlinarith only [hpow]


set_option maxHeartbeats 2500000 in
theorem collisionWeight_prod_le_of_subset {k r M : ℕ}
    (γ : Fin k → ℝ) (S : Finset (Fin k)) {a b : ℝ}
    (hglobal : ∀ j, collisionWeight r M γ j ≤ a)
    (hsmaller : ∀ j ∈ S, collisionWeight r M γ j ≤ a*b) :
    (∏ j, collisionWeight r M γ j) ≤ a^k*b^S.card := by
  calc
    _ ≤ ∏ j : Fin k, a*(if j ∈ S then b else 1) := by
      apply prod_le_prod₀ (fun j _ => by unfold collisionWeight; positivity)
      intro j _
      by_cases hj : j ∈ S
      · simpa only [if_pos hj] using hsmaller j hj
      · simpa only [if_neg hj,mul_one] using hglobal j
    _ = _ := by
      rw [prod_mul_distrib, ← prod_filter (fun j => j ∈ S) (fun _ => b)]
      simp

end PacketSmallRadical

end

section

open Finset

namespace PacketSmallRadical

set_option maxHeartbeats 2500000 in
theorem shifted_numerator_eq_pow_mul_odd
    (c : ℕ → ℕ) (s j K : ℕ) (hs : 1 ≤ s) (hj : 0 < j) (hjK : j ≤ K)
    (hc : ∀ i ∈ Icc j K, 0 < c i)
    (hcval : ∀ i ∈ Icc j K, (c i).factorization 2 + i.factorization 2 + s = s*i)
    (A b z : ℤ) (hA : Odd A) (hb : Odd b) :
    ∃ u : ℤ, Odd u ∧
      (∑ i ∈ Icc j K, A * (c i : ℤ) * (i.choose j : ℤ) * b^i * z^(i-j)) =
        (2 : ℤ)^((c j).factorization 2) * u := by
  let e := (c j).factorization 2
  let v := c j / 2^e
  have hjmem : j ∈ Icc j K := mem_Icc.mpr ⟨le_rfl, hjK⟩
  have hcj := hc j hjmem
  have hv : c j = 2^e * v := (Nat.ordProj_mul_ordCompl_eq_self (c j) 2).symm
  have hvo : Odd v := by
    apply Nat.not_even_iff_odd.mp
    rw [even_iff_two_dvd]
    exact Nat.not_dvd_ordCompl Nat.prime_two hcj.ne'
  let F : ℕ → ℤ := fun i => A * (c i : ℤ) * (i.choose j : ℤ) * b^i * z^(i-j)
  have hhead : F j = (2 : ℤ)^e * (A * (v : ℤ) * b^j) := by
    have hvZ : (c j : ℤ) = (2 : ℤ)^e * (v : ℤ) := by exact_mod_cast hv
    simp only [F, Nat.choose_self, Nat.cast_one, mul_one, Nat.sub_self, pow_zero]
    rw [hvZ]
    ring
  have htail : (2 : ℤ)^(e+1) ∣ ∑ i ∈ Ioc j K, F i := by
    apply Finset.dvd_sum
    intro i hi
    obtain ⟨hji, hiK⟩ := mem_Ioc.mp hi
    have hi' : i ∈ Icc j K := mem_Icc.mpr ⟨hji.le, hiK⟩
    have hci := (hc i hi').ne'
    have hi0 : i ≠ 0 := by omega
    have hchoose0 : i.choose j ≠ 0 := (Nat.choose_pos hji.le).ne'
    have hchoose1 : (i-1).choose (j-1) ≠ 0 := (Nat.choose_pos (by omega)).ne'
    have hfac := congrArg (fun n : ℕ => n.factorization 2)
      (Nat.choose_mul (n := i) (k := j) (s := 1) (show 1 ≤ j by omega))
    simp only [Nat.choose_one_right, Nat.factorization_mul hchoose0 hj.ne',
      Nat.factorization_mul hi0 hchoose1, Finsupp.add_apply] at hfac
    have hgap : s*j+s ≤ s*i := by
      simpa only [Nat.mul_add, Nat.mul_one] using Nat.mul_le_mul_left s (show j+1 ≤ i by omega)
    have hh := hcval i hi'
    have hj' := hcval j hjmem
    have hf : e+1 ≤ ((c i)*(i.choose j)).factorization 2 := by
      rw [Nat.factorization_mul hci hchoose0, Finsupp.add_apply]
      dsimp only [e]
      omega
    have hd := (Nat.prime_two.pow_dvd_iff_le_factorization
      (Nat.mul_ne_zero hci hchoose0)).mpr hf
    have hdZ : (2 : ℤ)^(e+1) ∣ (c i : ℤ) * (i.choose j : ℤ) := by exact_mod_cast hd
    have hm := dvd_mul_of_dvd_right hdZ A
    have hm' : (2 : ℤ)^(e+1) ∣ A*(c i : ℤ)*(i.choose j : ℤ) := by
      simpa only [mul_assoc] using hm
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hm' _) _
  obtain ⟨w, hw⟩ := htail
  have hvoZ : Odd (v : ℤ) := by exact_mod_cast hvo
  refine ⟨A * (v : ℤ) * b^j + 2*w, ((hA.mul hvoZ).mul hb.pow).add_even ⟨w, by ring⟩, ?_⟩
  change (∑ i ∈ Icc j K, F i) = _
  rw [Icc_eq_cons_Ioc hjK, sum_cons, hhead, hw, pow_succ]
  ring


section

open Polynomial

set_option maxHeartbeats 2500000 in
theorem shiftedPolynomial_coeff_eq_odd_div
    (c : ℕ → ℕ) (s k j K : ℕ) (hs : 1 ≤ s) (hj : 0 < j) (hjK : j ≤ K)
    (hc : ∀ i ∈ Icc j K, 0 < c i)
    (hcval : ∀ i ∈ Icc j K, (c i).factorization 2 + i.factorization 2 + s = s*i)
    (he : (c j).factorization 2 ≤ k-s)
    (A b z : ℤ) (hA : Odd A) (hb : Odd b) :
    ∃ u : ℤ, Odd u ∧
      (∑ i ∈ Icc 1 K,
        C ((A:ℝ)*(c i:ℝ)/(2:ℝ)^(k-s)) *
          (C ((b:ℝ)*(z:ℝ)) + C (b:ℝ) * X)^i).coeff j =
        (u:ℝ) / (2:ℝ)^(k-s-(c j).factorization 2) := by
  obtain ⟨u, hu, hsum⟩ := shifted_numerator_eq_pow_mul_odd c s j K hs hj hjK hc hcval A b z hA hb
  refine ⟨u, hu, ?_⟩
  have hfactor : C ((b:ℝ)*(z:ℝ)) + C (b:ℝ)*X = C (b:ℝ)*(X+C (z:ℝ)) := by
    rw [mul_add, ← map_mul, add_comm]
  have hsub : Icc j K ⊆ Icc 1 K := fun i hi =>
    mem_Icc.mpr ⟨(Nat.one_le_of_lt hj).trans (mem_Icc.mp hi).1, (mem_Icc.mp hi).2⟩
  let T (i : ℕ) : ℤ := A * (c i : ℤ) * (i.choose j : ℤ) * b^i * z^(i-j)
  calc
    _ = ∑ i ∈ Icc 1 K, (T i:ℝ)/(2:ℝ)^(k-s) := by
      rw [finsetSum_coeff]
      apply sum_congr rfl
      intro i hi
      rw [hfactor, coeff_C_mul, mul_pow, ← map_pow, coeff_C_mul, coeff_X_add_C_pow]
      push_cast [T]
      ring
    _ = ∑ i ∈ Icc j K, (T i:ℝ)/(2:ℝ)^(k-s) := by
      symm
      apply sum_subset hsub
      intro i hi hni
      have hij : i < j := by
        by_contra! hij
        exact hni (mem_Icc.mpr ⟨hij, (mem_Icc.mp hi).2⟩)
      simp [T, Nat.choose_eq_zero_of_lt hij]
    _ = (↑(∑ i ∈ Icc j K, T i) : ℝ)/(2:ℝ)^(k-s) := by
      simp only [Int.cast_sum, div_eq_mul_inv, Finset.sum_mul]
    _ = _ := by
      change (∑ i ∈ Icc j K, T i) = _ at hsum
      rw [hsum]
      push_cast
      have hpow : (2:ℝ)^(k-s) =
          (2:ℝ)^((c j).factorization 2)*(2:ℝ)^(k-s-(c j).factorization 2) := by
        rw [← pow_add, Nat.add_sub_cancel' he]
      rw [hpow]
      field_simp

end

end PacketSmallRadical

end

section

namespace PacketSmallRadical

open Finset Polynomial OAI.V2
open scoped BigOperators Classical

set_option maxHeartbeats 2500000 in
theorem selected_collisionWeight_le {k K s r : ℕ}
    (hk : 72≤k) (hr0 : 0<r) (hsK : s*K≤k) (hsk : 99*k≤100*(s*K))
    (hKr : K≤r) (hr : r≤2^(k/100)) (γ : Fin K → ℝ)
    {j : Fin K} (hj : j ∈ selectedDegrees K) (a : ℤ)
    (hcop : IsCoprime ((2^(k-s*(j.val+1)+(j.val+1).factorization 2):ℕ):ℤ) a)
    {τ : ℝ} (hτ0 : 0≤τ) (hτ : τ ≤ 1/(2:ℝ)^(2*k))
    (happrox : |γ j - (a:ℝ)/((2:ℝ)^(k-s*(j.val+1)+(j.val+1).factorization 2))| ≤ τ) :
    collisionWeight r (2^s) γ j ≤ 1/(2:ℝ)^(k/8) := by
  let d := j.val+1
  let M := (2:ℕ)^s
  let m := (M:ℝ)^d
  let L := r*M^d
  let q := (2:ℕ)^(k-s*d+d.factorization 2)
  have hM : 1≤M := Nat.one_le_pow s 2 (by decide)
  have hm0 : 0 < m := by dsimp only [m]; positivity
  have hL0 : (0:ℝ)<L := by dsimp only [L]; positivity
  have hL : (L:ℝ)=(r:ℝ)*m := by simp only [L,m,Nat.cast_mul,Nat.cast_pow]
  have hLm : m≤(L:ℝ) := by
    rw [hL]
    exact le_mul_of_one_le_left hm0.le (by exact_mod_cast hr0)
  have hδ : 2*V46 r M j = 1/(8*(L:ℝ)) := by
    unfold V46
    rw [hL]
    change 2*(1/(16*(r:ℝ)*m))=1/(8*((r:ℝ)*m))
    field_simp <;> norm_num
  have hmexp : m=(2:ℝ)^(s*d) := by
    simp only [m,M,Nat.cast_pow,Nat.cast_ofNat,pow_mul]
  obtain ⟨hnear,htail,hscale⟩ := selectedDegree_rational_scales hk hr0 hj hsK hsk hKr hr hτ0 hτ
  have hnearZ : 2*(L:ℤ)<(q:ℤ) := by exact_mod_cast hnear
  have happrox' : |γ j - (a:ℝ)/(q:ℝ)|≤τ := by
    simpa only [q,Nat.cast_pow,Nat.cast_ofNat,d] using happrox
  have hbound := collisionWeight_le_of_rational_approximation hr0 hM γ j a (q:ℤ)
    hnearZ hcop hτ0 (by simpa only [Int.cast_natCast] using happrox')
  simp only [Int.cast_natCast] at hbound
  change collisionWeight r M γ j ≤
    (2*(q:ℝ)*(2*V46 r M j+τ*(L:ℝ))+1)/m at hbound
  have hδsmall : 2*V46 r M j + τ*(L:ℝ) ≤ 1/(2*m) := calc
    _ ≤ 1/(8*(L:ℝ)) + 1/(8*(L:ℝ)) := add_le_add hδ.le htail
    _ = 1/(4*(L:ℝ)) := by field_simp; ring
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) (by linarith)
  apply hbound.trans
  calc
    _ ≤ (2*(q:ℝ)*(1/(2*m))+1)/m :=
      div_le_div_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_left hδsmall (by positivity)) le_rfl) hm0.le
    _ = (q:ℝ)/m^2+1/m := by field_simp <;> ring
    _ ≤ _ := by rw [hmexp]; exact hscale

set_option maxHeartbeats 2500000 in
theorem postnikov_collision_weight_budget
    (c : ℕ → ℕ) (k K s : ℕ) (hk : 72≤k) (hK : 240≤K)
    (hs : 1 ≤ s) (hsK : s*K≤k) (hsk : 99*k≤100*(s*K))
    (hr : Vp K ≤ 2^(k/100))
    (hc : ∀ i ∈ Icc 1 K, 0<c i)
    (hcval : ∀ i ∈ Icc 1 K, (c i).factorization 2+i.factorization 2+s=s*i)
    (A b z : ℤ) (hA : Odd A) (hb : Odd b) (γ : Fin K → ℝ)
    (hpert : ∀ j ∈ selectedDegrees K,
      |γ j - (∑ i ∈ Icc 1 K,
        C ((A:ℝ)*(c i:ℝ)/(2:ℝ)^(k-s)) *
          (C ((b:ℝ)*(z:ℝ)) + C (b:ℝ)*X)^i).coeff (j.val+1)| ≤ 1/(2:ℝ)^(2*k)) :
    let M := (2:ℕ)^s
    (M:ℝ)^((K:ℝ)^2/1024) * (∏ j, collisionWeight (Vp K) M γ j) ≤
      (V3s K (Vp K))^K * (2:ℝ)^(-(k:ℝ)*(K:ℝ)/300) := by
  let M := (2:ℕ)^s
  let r := Vp K
  let B := V3s K r
  have hr0 : 0<r := V8v (by omega : 2≤K)
  have hKr : K≤r := by unfold r Vp; nlinarith
  have hM : 1≤M := Nat.one_le_pow s 2 (by decide)
  have hB : (1:ℝ)≤B := by
    dsimp only [B]
    linarith only [V17l K r, Nat.cast_nonneg (α:=ℝ) r]
  have hglobal (j : Fin K) : collisionWeight r M γ j≤B :=
    (collisionWeight_le_trivial hM γ j).trans (V17l K r)
  have hgood (j : Fin K) (hj : j ∈ selectedDegrees K) :
      collisionWeight r M γ j ≤ B*(1/(2:ℝ)^(k/8)) := by
    let d := j.val+1
    have hd0 : 0<d := by dsimp only [d]; omega
    have hdK : d≤K := j.isLt
    have hsub : Icc d K ⊆ Icc 1 K := fun i hi =>
      mem_Icc.mpr ⟨hd0.trans_le (mem_Icc.mp hi).1, (mem_Icc.mp hi).2⟩
    have hval := hcval d (mem_Icc.mpr ⟨hd0,hdK⟩)
    have hsd : s*d≤k := (Nat.mul_le_mul_left s hdK).trans hsK
    have he : (c d).factorization 2≤k-s := by omega
    have heq : k-s-(c d).factorization 2 = k-s*d+d.factorization 2 := by omega
    obtain ⟨u, hu, hcoeff⟩ := shiftedPolynomial_coeff_eq_odd_div c s k d K hs hd0 hdK
      (fun i hi => hc i (hsub hi)) (fun i hi => hcval i (hsub hi)) he A b z hA hb
    have hq : IsCoprime ((2^(k-s*d+d.factorization 2):ℕ):ℤ) u := by
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using
        (hu.isCoprime_two.pow_right : IsCoprime u ((2:ℤ)^(k-s*d+d.factorization 2))).symm
    have hh := hpert j hj
    dsimp only [d] at hcoeff heq
    rw [hcoeff,heq] at hh
    have hbnd := selected_collisionWeight_le hk hr0 hsK hsk hKr hr γ hj u hq
      (show (0:ℝ)≤1/(2:ℝ)^(2*k) by positivity) le_rfl hh
    exact hbnd.trans (le_mul_of_one_le_left (by positivity) hB)
  have hp := collisionWeight_prod_le_of_subset γ (selectedDegrees K) hglobal hgood
  exact selectedDegree_product_scaling hk hK hsK (zero_le_one.trans hB) hp


set_option maxHeartbeats 2500000 in
theorem postnikov_logarithmic_doubleWeylSum_le :
    ∃ R₀ : ℕ, ∀ (c : ℕ → ℕ) (k K s H N : ℕ),
      72≤k → 240≤K → 1 ≤ s → s*K≤k → 99*k≤100*(s*K) →
      Vp K≤2^(k/100) → k≤H → 200*H≤N*K →
      (∀ i ∈ Icc 1 K, 0<c i) →
      (∀ i ∈ Icc 1 K, (c i).factorization 2+i.factorization 2+s=s*i) →
      ∀ (A b z : ℤ), Odd A → Odd b →
      ∀ (stride base t : ℝ), 0 ≤ stride → stride≤(2:ℝ)^(4*s) →
      (2:ℝ)^N≤base → |t| ≤ (2:ℝ)^H →
      let M := (2:ℕ)^s
      let P : ℝ[X] := ∑ i ∈ Icc 1 K,
        C ((A:ℝ)*(c i:ℝ)/(2:ℝ)^(k-s)) * (C ((b:ℝ)*(z:ℝ)) + C (b:ℝ)*X)^i
      let γ : Fin K → ℝ := fun j =>
        (P - C (t/(2*Real.pi))*logarithmTaylor K base stride).coeff (j.val+1)
      ‖doubleWeylSum M M γ‖/(M:ℝ)^2 ≤
        (R₀+K+32:ℝ)^6 * (2:ℝ)^((-(k:ℝ)*(K:ℝ)/300)/((2*Vp K*Vp K:ℕ):ℝ)) := by
  obtain ⟨R₀,hWeyl⟩ := doubleWeylSum_le_of_collision_weights
  refine ⟨R₀,?_⟩
  intro c k K s H N hk hK hs hsK hsk hr hkH hN hc hcval A b z hA hb stride base t
    hstride hstrideUpper hbase ht
  let M := (2:ℕ)^s
  let P : ℝ[X] := ∑ i ∈ Icc 1 K,
    C ((A:ℝ)*(c i:ℝ)/(2:ℝ)^(k-s)) * (C ((b:ℝ)*(z:ℝ)) + C (b:ℝ)*X)^i
  let γ : Fin K → ℝ := fun j =>
    (P - C (t/(2*Real.pi))*logarithmTaylor K base stride).coeff (j.val+1)
  change ‖doubleWeylSum M M γ‖/(M:ℝ)^2 ≤ _
  have hM : 1≤M := Nat.one_le_pow s 2 (by decide)
  apply hWeyl K (by omega) M hM γ
  apply postnikov_collision_weight_budget c k K s hk hK hs hsK hsk hr hc hcval A b z hA hb γ
  intro j hj
  exact logarithmTaylor_phase_perturbation (by omega) hsK hkH hN P j hj
    hstride hstrideUpper hbase ht

end PacketSmallRadical

end

section

namespace PacketSmallRadical

open Finset Polynomial OAI.V2
open scoped BigOperators

set_option maxHeartbeats 2500000 in
noncomputable def shiftedPostnikovPolynomial (c : ℕ → ℕ) (k K s A : ℕ) (b z : ℤ) : ℝ[X] :=
  ∑ i ∈ Icc 1 K,
    C ((A:ℝ)*(c i:ℝ)/(2:ℝ)^(k-s)) * (C ((b:ℝ)*(z:ℝ)) + C (b:ℝ)*X)^i

set_option maxHeartbeats 2500000 in
theorem shiftedPostnikovPolynomial_natDegree (c : ℕ → ℕ) (k K s A : ℕ) (b z : ℤ) :
    (shiftedPostnikovPolynomial c k K s A b z).natDegree≤K := by
  have hl : (C ((b:ℝ)*(z:ℝ)) + C (b:ℝ)*X).natDegree≤1 := by
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · rw [natDegree_C]
      omega
    · exact (natDegree_C_mul_le _ _).trans (by simp)
  unfold shiftedPostnikovPolynomial
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have hpow : ((C ((b:ℝ)*(z:ℝ))+C (b:ℝ)*X)^i).natDegree ≤ i := by
    simpa only [mul_one] using natDegree_pow_le_of_le i hl
  exact (natDegree_C_mul_le _ _).trans (hpow.trans (mem_Icc.mp hi).2)

set_option maxHeartbeats 2500000 in
theorem addCircle_toCircle_eq_additivePhase (y : ℝ) :
    (AddCircle.toCircle (y:UnitAddCircle):ℂ)=additivePhase y := by
  rw [AddCircle.toCircle,Function.Periodic.lift_coe,Circle.coe_exp]
  unfold additivePhase
  congr 1
  push_cast
  ring

set_option maxHeartbeats 2500000 in
theorem fourierDoubleSum_eq_doubleWeylSum {K : ℕ} (M : ℕ) (γ : Fin K → ℝ) :
    fourierDoubleSum M γ=doubleWeylSum M M γ := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/- Quantitative block bound with the exact character phase formula supplied by
`Binary13.dD.ayB`. The output applies to every block length. The two coefficient
hypotheses are supplied by `Binary13.dD.TE` and `Binary13.dD.RZ`. -/
set_option maxHeartbeats 2500000 in
theorem postnikov_progression_block_exists_bound :
    ∃ R₀ : ℕ, ∀ (c : ℕ → ℕ) (k K s H N d start length : ℕ) (t : ℝ),
      72≤k → 240≤K → 1 ≤ s → s*K≤k → 99*k≤100*(s*K) →
      Vp K≤2^(k/100) → k≤H → 200*H≤N*K → d≤2^s → (2:ℝ)^N ≤ start →
      |t| ≤ (2:ℝ)^H →
      (∀ i ∈ Icc 1 K, 0<c i) →
      (∀ i ∈ Icc 1 K, (c i).factorization 2+i.factorization 2+s=s*i) →
      ∀ χ : DirichletCharacter ℂ (2^k*d),
      (∃ (A : ℕ) (b : ℤ), Odd A ∧ Odd b ∧ ∀ z w : ℤ,
        χ (((start:ℤ)+2^s*(d:ℤ)*(z+w):ℤ):ZMod (2^k*d)) =
          χ (start:ZMod (2^k*d)) * (AddCircle.toCircle
            (((shiftedPostnikovPolynomial c k K s A b z).eval (w:ℝ):ℝ):UnitAddCircle):ℂ)) →
      ‖∑ n∈range length,twistedCharacterProgression χ start (2^s*d) t n‖ ≤
        (length:ℝ)*((R₀+K+32:ℝ)^6 * (2:ℝ)^((-(k:ℝ)*(K:ℝ)/300)/((2*Vp K*Vp K:ℕ):ℝ)) +
          2/(2:ℝ)^(2*k)) + 2*((2^s:ℕ):ℝ)^2 := by
  obtain ⟨R₀,hW⟩ := postnikov_logarithmic_doubleWeylSum_le
  refine ⟨R₀,?_⟩
  intro c k K s H N d start length t hk hK hs hsK hsk hr hkH hN hd hstart ht hc hcval χ hphase
  obtain ⟨A,b,hA,hb,hphase⟩ := hphase
  let E := (R₀+K+32:ℝ)^6 * (2:ℝ)^((-(k:ℝ)*(K:ℝ)/300)/((2*Vp K*Vp K:ℕ):ℝ))
  have hstride : (2:ℕ)^s*d≤2^(2*s) := by
    rw [show 2*s=s+s by omega,pow_add]
    exact Nat.mul_le_mul_left _ hd
  change ‖∑ n∈range length,twistedCharacterProgression χ start (2^s*d) t n‖ ≤ _* (E+_)+_
  apply norm_dyadicTwistedCharacterProgression_le χ length t E (by omega) hs hsK hkH hN hstride hstart ht
  intro n _
  let P := shiftedPostnikovPolynomial c k K s A b (n:ℤ)
  refine ⟨χ (start:ZMod (2^k*d)),P,χ.norm_le_one _,shiftedPostnikovPolynomial_natDegree _ _ _ _ _ _ _,?_,?_⟩
  · intro w _
    have h := hphase (n:ℤ) (w:ℤ)
    simp only [addCircle_toCircle_eq_additivePhase] at h
    push_cast at h ⊢
    exact h
  · rw [fourierDoubleSum_eq_doubleWeylSum]
    have hbase : (2:ℝ)^N≤((start+2^s*d*n:ℕ):ℝ) := hstart.trans (by
      exact_mod_cast (show start ≤ start+2^s*d*n by omega))
    have hscale : ((2^s*d:ℕ):ℝ)≤(2:ℝ)^(4*s) := by
      have hstride' : ((2^s*d:ℕ):ℝ)≤(2:ℝ)^(2*s) := by exact_mod_cast hstride
      exact hstride'.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have h := hW c k K s H N hk hK hs hsK hsk hr hkH hN hc hcval
      (A:ℤ) b (n:ℤ) (by exact_mod_cast hA) hb _ _ t (by positivity) hscale hbase ht
    have hh := (div_le_iff₀ (by positivity : 0<((2^s:ℕ):ℝ)^2)).mp h
    simpa only [P,E,shiftedPostnikovPolynomial,Int.cast_natCast,mul_comm] using hh

end PacketSmallRadical

end

section

/- Finite splitting from the verified BinaryShiftThirteen declarations
Binary13.dD.K4, Binary13.dD.akf, and Binary13.dD.ahS. -/
namespace PacketSmallRadical

open Finset
open scoped BigOperators

set_option maxHeartbeats 2500000 in
theorem sum_range_mul_eq_residue_sums {E:Type*} [AddCommMonoid E] (f:ℕ→E) (M H:ℕ):
  (∑n∈range (M*H),f n)=∑a∈range M,∑j∈range H,f (a+M*j):=by
 have h:=(finProdFinEquiv (m:=H) (n:=M)).sum_comp
  (fun n:Fin (H*M)=>f n.val)
 simp only [Fintype.sum_prod_type] at h
 change (∑j:Fin H,∑a:Fin M,f (a.val+M*j.val))=∑n:Fin (H*M),f n.val at h
 calc
  _=∑n:Fin (H*M),f n.val:=by rw [Fin.sum_univ_eq_sum_range]; rw [Nat.mul_comm H M]
  _=∑j:Fin H,∑a:Fin M,f (a.val+M*j.val):=h.symm
  _=∑j:Fin H,∑a∈range M,f (a+M*j.val):=by
   apply sum_congr rfl
   intro j hj
   exact Fin.sum_univ_eq_sum_range (fun a=>f (a+M*j.val)) M
  _=∑j∈range H,∑a∈range M,f (a+M*j):=
   Fin.sum_univ_eq_sum_range (fun j=>∑a∈range M,f (a+M*j)) H
  _=_:=sum_comm
set_option maxHeartbeats 2500000 in
theorem norm_sum_le_of_residue_bounds (f:ℕ→ℂ) (M H:ℕ) (A:ℝ)
  (h:∀a<M, ‖∑j∈range H,f (a+M*j)‖ ≤A):
  ‖∑n∈range (M*H),f n‖ ≤(M:ℝ)*A:=by
 rw [sum_range_mul_eq_residue_sums]
 calc
  _≤∑a∈range M, ‖∑j∈range H,f (a+M*j)‖ :=norm_sum_le _ _
  _≤∑a∈range M,A:=sum_le_sum fun a ha=>h a (mem_range.mp ha)
  _=_:=by simp
set_option maxHeartbeats 2500000 in
theorem norm_sum_le_of_block_bounds (f:ℕ→ℂ) (T D:ℕ) (hT:0<T)
  (A:ℝ) (hA:0≤A) (hpoint:∀n, ‖f n‖ ≤1)
  (hblock:∀j, ‖∑n∈range T,f (j*T+n)‖ ≤A*T):
  ‖∑n∈range D,f n‖ ≤A*D+T:=by
 have hD:D=(D/T)*T+D %T:=by simpa only [Nat.mul_comm] using (Nat.div_add_mod D T).symm
 conv_lhs=>rw [hD,sum_range_add]
 apply (norm_add_le _ _).trans
 have hfull: ‖∑n∈range (D/T*T),f n‖ ≤A*(D/T*T:ℕ):=by
  rw [Nat.mul_comm (D/T) T,sum_range_mul_eq_residue_sums]
  rw [sum_comm]
  calc
   _≤∑j∈range (D/T), ‖∑a∈range T,f (a+T*j)‖ :=norm_sum_le _ _
   _≤∑j∈range (D/T),A*T:=by
    apply sum_le_sum
    intro j hj
    simpa only [Nat.add_comm,Nat.mul_comm] using hblock j
   _=_:=by simp; ring
 have htail: ‖∑n∈range (D %T),f ((D/T)*T+n)‖ ≤(D %T:ℕ):=by
  calc
   _≤∑n∈range (D %T), ‖f ((D/T)*T+n)‖ :=norm_sum_le _ _
   _≤∑n∈range (D %T),(1:ℝ):=sum_le_sum fun _ _=>hpoint _
   _=_:=by simp
 have a4E:((D/T*T:ℕ):ℝ)≤D:=by exact_mod_cast Nat.div_mul_le_self D T
 have a4V:((D %T:ℕ):ℝ)≤T:=by exact_mod_cast (Nat.mod_lt D hT).le
 have hmul:=mul_le_mul_of_nonneg_left a4E hA
 linarith only [hfull,htail,a4V,hmul]

/- Combine progression blocks of length `M^3` over a contiguous interval.
The incomplete contiguous block has fewer than `stride*M^3` terms. -/
set_option maxHeartbeats 2500000 in
theorem norm_twistedCharacterInterval_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    (X D stride M : ℕ) (t E : ℝ) (hstride : 0 < stride) (hM : 0<M) (hE : 0≤E)
    (hprogression : ∀ start : ℕ, X ≤ start →
      ‖∑ n∈range (M^3),twistedCharacterProgression χ start stride t n‖ ≤
        (M:ℝ)^3*E+2*(M:ℝ)^2) :
    ‖∑ n∈range D,twistedCharacterProgression χ X 1 t n‖ ≤
      (E+2/(M:ℝ))*(D:ℝ)+((stride*M^3:ℕ):ℝ) := by
  let T := stride*M^3
  let f := twistedCharacterProgression χ X 1 t
  have hf (n : ℕ) : ‖f n‖≤1 := by
    unfold f twistedCharacterProgression
    rw [norm_mul,Complex.norm_exp_I_mul_ofReal,mul_one]
    exact χ.norm_le_one _
  apply norm_sum_le_of_block_bounds f T D (by dsimp only [T]; positivity)
    (E+2/(M:ℝ)) (by positivity) hf
  intro i
  have hresidue (a : ℕ) (_ : a < stride) :
      ‖∑ n∈range (M^3),f (i*T+(a+stride*n))‖ ≤ (M:ℝ)^3*E+2*(M:ℝ)^2 := by
    have hstart : X≤X+i*T+a := by omega
    simpa only [f,twistedCharacterProgression,one_mul,Nat.add_assoc] using
      hprogression (X+i*T+a) hstart
  have h := norm_sum_le_of_residue_bounds (fun n => f (i*T+n)) stride (M^3)
    ((M:ℝ)^3*E+2*(M:ℝ)^2) hresidue
  apply h.trans_eq
  have hM' : (0:ℝ)<M := by exact_mod_cast hM
  simp only [T,Nat.cast_mul,Nat.cast_pow]
  field_simp

set_option maxHeartbeats 2500000 in
theorem dyadic_interval_tail_ratio_le {k K s H N d X : ℕ} (hK : 0<K)
    (hsK : s*K≤k) (hkH : k≤H) (hN : 200*H≤N*K) (hd : d≤2^s)
    (hX : (2:ℝ)^N≤X) :
    (((2^s*d)*(2^s)^3:ℕ):ℝ)/(X:ℝ)≤1/(2:ℝ)^(195*s) := by
  have hN' : 200*s≤N := by
    by_contra! h
    have hm := Nat.mul_lt_mul_of_pos_right h hK
    rw [Nat.mul_assoc] at hm
    omega
  have hX' : (0:ℝ)<X := (by positivity : (0:ℝ)<(2:ℝ)^N).trans_le hX
  have hTnat : (2:ℕ)^s*d*(2^s)^3≤2^(5*s) := calc
    _ ≤ 2^s*2^s*(2^s)^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd)
    _ = (2:ℕ)^(s+s+s*3) := by rw [pow_add,pow_add,pow_mul]
    _ = _ := by congr 1; omega
  have hT : (((2^s*d)*(2^s)^3:ℕ):ℝ)≤(2:ℝ)^(5*s) := by exact_mod_cast hTnat
  have hbound : (2:ℝ)^(5*s)≤(X:ℝ)/(2:ℝ)^(195*s) := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [← pow_add]
    exact (pow_le_pow_right₀ (by norm_num) (by omega)).trans hX
  calc
    _ ≤ (2:ℝ)^(5*s)/(X:ℝ) := div_le_div_of_nonneg_right hT hX'.le
    _ ≤ ((X:ℝ)/(2:ℝ)^(195*s))/(X:ℝ) := div_le_div_of_nonneg_right hbound hX'.le
    _ = _ := by field_simp


end PacketSmallRadical

end

section

namespace PacketSmallRadical

open Finset
open scoped BigOperators

set_option maxHeartbeats 2500000 in
private theorem inv_two_pow_anti {i j : ℕ} (hij : i ≤ j) :
    1 / (2 : ℝ)^j ≤ 1 / (2 : ℝ)^i :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hij)

/- The progression bounds imply the decay needed for every initial segment of a
    dyadic block. The last term comes from the incomplete contiguous block. -/
set_option maxHeartbeats 2500000 in
theorem norm_twistedCharacterInterval_le_dyadic_decay
    {k K s H N d X D : ℕ} (χ : DirichletCharacter ℂ (2^k*d)) (t E : ℝ)
    (hK : 0 < K) (hd₀ : 0 < d) (hE₀ : 0 ≤ E)
    (hsK : s*K ≤ k) (hkH : k ≤ H) (hN : 200*H ≤ N*K) (hd : d ≤ 2^s)
    (hX : (2:ℝ)^N ≤ X) (hDX : D ≤ X)
    (hEs : E ≤ 1/(2:ℝ)^(20*K)) (hs : 20*K ≤ s) (hk : 20*K ≤ 2*k)
    (hprogression : ∀ start : ℕ, X ≤ start →
      ‖∑ n∈range ((2^s:ℕ)^3), twistedCharacterProgression χ start (2^s*d) t n‖ ≤
        ((2^s:ℕ):ℝ)^3 * (E+2/(2:ℝ)^(2*k)) + 2*((2^s:ℕ):ℝ)^2) :
    ‖∑ n∈range D, twistedCharacterProgression χ X 1 t n‖ ≤
      (6/(2:ℝ)^(20*K))*(X:ℝ) := by
  have hX₀ : (0:ℝ) < X := (by positivity : 0 < (2:ℝ)^N).trans_le hX
  have hB := norm_twistedCharacterInterval_le χ X D (2^s*d) (2^s) t
    (E+2/(2:ℝ)^(2*k)) (by positivity) (by positivity) (by positivity) hprogression
  have htail := (div_le_iff₀ hX₀).mp
    (dyadic_interval_tail_ratio_le hK hsK hkH hN hd hX)
  have hSk : 20*K ≤ 195*s := hs.trans (by omega)
  have hsE : 2/(2:ℝ)^s ≤ 2/(2:ℝ)^(20*K) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ (by norm_num) hs)
  have hkE : 2/(2:ℝ)^(2*k) ≤ 2/(2:ℝ)^(20*K) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ (by norm_num) hk)
  have hE : E+2/(2:ℝ)^(2*k)+2/(((2^s:ℕ):ℝ)) ≤ 5/(2:ℝ)^(20*K) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc
      _ ≤ 1/(2:ℝ)^(20*K)+2/(2:ℝ)^(20*K)+2/(2:ℝ)^(20*K) := by
        exact add_le_add (add_le_add hEs hkE) hsE
      _ = _ := by ring
  have hTail :
      ((((2^s*d)*(2^s)^3:ℕ):ℝ)) ≤ (1/(2:ℝ)^(20*K))*(X:ℝ) :=
    htail.trans (mul_le_mul_of_nonneg_right (inv_two_pow_anti hSk) hX₀.le)
  calc
    _ ≤ _ := hB
    _ ≤ (5/(2:ℝ)^(20*K))*(X:ℝ) + (1/(2:ℝ)^(20*K))*(X:ℝ) := by
      apply add_le_add _ hTail
      exact mul_le_mul hE (by exact_mod_cast hDX) (Nat.cast_nonneg _) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 2500000 in
private theorem dyadic_rpow_le_pow {j m : ℕ} {a : ℝ} (h : (j:ℝ)*a ≤ m) :
    ((2^j:ℕ):ℝ)^a ≤ (2:ℝ)^m := by
  rw [Nat.cast_pow, Nat.cast_ofNat]
  calc
    _ = (2:ℝ)^((j:ℝ)*a) := (Real.rpow_natCast_mul (by norm_num) j a).symm
    _ ≤ (2:ℝ)^(m:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h
    _ = _ := Real.rpow_natCast _ _

/- The initial blocks cost at most `2^201` per block, and decay of the
    remaining blocks cancels the loss from the real part. -/
set_option maxHeartbeats 2500000 in
theorem small_odd_dyadic_weight_bounds {H K N : ℕ} {σ : ℝ} (hH : 0 < H)
    (hNK : N*K ≤ 201*H) (hσ : 1-(K:ℝ)/(H:ℝ) ≤ σ) :
    ((2^N:ℕ):ℝ)^(max (1-σ) 0) ≤ (2:ℝ)^201 ∧
      (6/(2:ℝ)^(20*K))*((2^(10*H):ℕ):ℝ)^(max (1-σ) 0) ≤ 6 := by
  have hH₀ : (0:ℝ) < H := by exact_mod_cast hH
  have ha : max (1-σ) 0 ≤ (K:ℝ)/(H:ℝ) :=
    max_le (by linarith only [hσ]) (by positivity)
  have hn : (N:ℝ)*max (1-σ) 0 ≤ 201 := by
    calc
      _ ≤ (N:ℝ)*((K:ℝ)/(H:ℝ)) := mul_le_mul_of_nonneg_left ha (by positivity)
      _ = ((N:ℝ)*(K:ℝ))/(H:ℝ) := by rw [mul_div_assoc]
      _ ≤ 201 := (div_le_iff₀ hH₀).mpr (by exact_mod_cast hNK)
  have hp : ((10*H:ℕ):ℝ)*max (1-σ) 0 ≤ ((20*K:ℕ):ℝ) := by
    push_cast
    calc
      _ ≤ 10*(H:ℝ)*((K:ℝ)/(H:ℝ)) := mul_le_mul_of_nonneg_left ha (by positivity)
      _ = 10*(K:ℝ) := by field_simp
      _ ≤ _ := by linarith only [Nat.cast_nonneg (α:=ℝ) K]
  refine ⟨dyadic_rpow_le_pow (m:=201) (by exact hn), ?_⟩
  calc
    _ ≤ (6/(2:ℝ)^(20*K))*(2:ℝ)^(20*K) :=
      mul_le_mul_of_nonneg_left (dyadic_rpow_le_pow hp) (by positivity)
    _ = _ := div_mul_cancel₀ _ (by positivity)

/- The remainder past `2^(10*H)` is at most one, for the explicit
    truncation remainder in `Binary13.Bc.Ostmann.Dirichlet.RU`. -/
set_option maxHeartbeats 2500000 in
theorem small_odd_dyadic_remainder_le_one {H q : ℕ} {σ u : ℝ} (hH : 1 ≤ H)
    (hq : q ≤ 2^H) (hσ : (1:ℝ)/2 ≤ σ) (hu : u ≤ (2:ℝ)^(H+1)) :
    (q:ℝ)*(1+u/σ)*((2^(10*H):ℕ):ℝ)^(-σ) ≤ 1 := by
  have hσ₀ : 0 < σ := (by norm_num : (0:ℝ) < 1/2).trans_le hσ
  have hq' : (q:ℝ) ≤ (2:ℝ)^H := by exact_mod_cast hq
  have hu' : u/σ ≤ (2:ℝ)^(H+2) := by
    calc
      _ ≤ (2:ℝ)^(H+1)/σ := div_le_div_of_nonneg_right hu hσ₀.le
      _ ≤ (2:ℝ)^(H+1)/(1/2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hσ
      _ = _ := by rw [show H+2 = H+1+1 by omega, pow_succ]; ring
  have hTop : 1+u/σ ≤ (2:ℝ)^(H+3) := by
    have hOne : (1:ℝ) ≤ (2:ℝ)^(H+2) := one_le_pow₀ (by norm_num)
    rw [show H+3 = H+2+1 by omega, pow_succ]
    linarith only [hOne, hu']
  have hPow : ((2^(10*H):ℕ):ℝ)^(-σ) ≤ 1/(2:ℝ)^(5*H) := by
    have hBase : (1:ℝ) ≤ ((2^(10*H):ℕ):ℝ) := by
      exact_mod_cast (Nat.one_le_pow (10*H) 2 (by decide))
    calc
      _ ≤ ((2^(10*H):ℕ):ℝ)^(-(1/2:ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hBase (neg_le_neg hσ)
      _ = (2:ℝ)^(-((5*H:ℕ):ℝ)) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast_mul (by norm_num)]
        congr 1
        push_cast
        ring
      _ = _ := by rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
  have hCoeff : (q:ℝ)*(1+u/σ) ≤ (2:ℝ)^H*(2:ℝ)^(H+3) :=
    (mul_le_mul_of_nonneg_left hTop (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hq' (by positivity))
  calc
    _ ≤ ((2:ℝ)^H*(2:ℝ)^(H+3))*(1/(2:ℝ)^(5*H)) :=
      mul_le_mul hCoeff hPow (by positivity) (by positivity)
    _ = (2:ℝ)^(H+(H+3))/(2:ℝ)^(5*H) := by rw [← pow_add, mul_one_div]
    _ ≤ 1 := (div_le_one₀ (by positivity)).mpr
      (pow_le_pow_right₀ (by norm_num) (by omega))

set_option maxHeartbeats 2500000 in
theorem norm_complex_le_dyadic_succ {H : ℕ} (hH : 1 ≤ H) {z : ℂ}
    (hre₀ : 0 ≤ z.re) (hre : z.re ≤ 2) (him : |z.im| ≤ (2:ℝ)^H) :
    ‖z‖ ≤ (2:ℝ)^(H+1) := by
  have h2 : (2:ℝ) ≤ (2:ℝ)^H := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hH
  have h := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_nonneg hre₀] at h
  rw [pow_succ]
  linarith only [h, hre, him, h2]

end PacketSmallRadical

end

section

namespace PacketSmallRadical

open Finset
open scoped BigOperators

set_option maxHeartbeats 2500000 in
private theorem norm_dyadic_weightedInterval_le_of_decay {q K X D : ℕ}
    (χ : DirichletCharacter ℂ q) (z : ℂ) (hX : 0 < X) (hD : D ≤ X) (hσ : 0 ≤ z.re)
    (hS : ∀ d ≤ X, ‖∑ n∈range d, twistedCharacterProgression χ X 1 z.im n‖ ≤
      (6/(2:ℝ)^(20*K))*(X:ℝ)) :
    ‖∑ n∈range D, χ ((X+n:ℕ):ZMod q)*((X+n:ℕ):ℂ)^(-z)‖ ≤
      (6/(2:ℝ)^(20*K))*(X:ℝ)^(1-z.re) := by
  have hX' : (X:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hX.ne'
  have h := Binary13.dD.UN χ X D hX z hσ
    ((6/(2:ℝ)^(20*K))*(X:ℝ)) (by positivity) (by
      intro d hd
      simpa only [Binary13.dD.jV, twistedCharacterProgression, one_mul,
        Int.cast_natCast] using hS d (hd.trans hD))
  refine h.trans_eq ?_
  rw [show 1-z.re = -z.re+1 by ring, Real.rpow_add_one hX']
  ring

/- Uniform (O(H)) growth from decay in the initial segments, using dyadic
    summation by parts and the truncation formula of `BinaryShiftThirteen`. -/
set_option maxHeartbeats 2500000 in
theorem norm_LFunction_le_of_dyadic_interval_decay
    {q H K N : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (z : ℂ) (hH : 1 ≤ H) (hKH : 2*K ≤ H) (hNK : N*K ≤ 201*H)
    (hNP : N ≤ 10*H) (hq : q ≤ 2^H)
    (hre : 1-(K:ℝ)/(H:ℝ) ≤ z.re) (hre' : z.re ≤ 2) (him : |z.im| ≤ (2:ℝ)^H)
    (hS : ∀ X : ℕ, (2:ℝ)^N ≤ X → ∀ D ≤ X,
      ‖∑ n∈range D, twistedCharacterProgression χ X 1 z.im n‖ ≤
        (6/(2:ℝ)^(20*K))*(X:ℝ)) :
    ‖χ.LFunction z‖ ≤ (10*(2:ℝ)^201+62)*(H:ℝ) := by
  have hH₀ : (0:ℝ) < H := by exact_mod_cast (show 0 < H from hH)
  have hKH' : (2:ℝ)*(K:ℝ) ≤ (H:ℝ) := by exact_mod_cast hKH
  have hFrac : (K:ℝ)/(H:ℝ) ≤ 1/2 :=
    (div_le_iff₀ hH₀).mpr (by linarith only [hKH'])
  have hσ : (1:ℝ)/2 ≤ z.re := by linarith only [hre, hFrac]
  have hσ₀ : 0 < z.re := (by norm_num : (0:ℝ) < 1/2).trans_le hσ
  have hnorm := norm_complex_le_dyadic_succ hH hσ₀.le hre' him
  have ⟨hhead, hrest⟩ := small_odd_dyadic_weight_bounds (show 0<H from hH) hNK hre
  have hdyadic := Binary13.dD.aiL χ (10*H) N hNP z hσ₀.le
    (6/(2:ℝ)^(20*K)) (by positivity) (by
      intro j hj _
      have hX : (2:ℝ)^N ≤ ((2^j:ℕ):ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat]
        exact pow_le_pow_right₀ (by norm_num) hj
      exact norm_dyadic_weightedInterval_le_of_decay χ z (by positivity)
        le_rfl hσ₀.le (hS (2^j) hX))
  have hpoly : ‖∑ n∈Ico (1:ℕ) (2^(10*H)), χ (n:ZMod q)*(n:ℂ)^(-z)‖ ≤
      (N:ℝ)*(2:ℝ)^201+60*(H:ℝ) := by
    refine hdyadic.trans ?_
    calc
      _ ≤ (N:ℝ)*(2:ℝ)^201+6*((10*H:ℕ):ℝ) := by
        apply add_le_add (mul_le_mul_of_nonneg_left hhead (Nat.cast_nonneg _))
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right hrest (Nat.cast_nonneg _)
      _ = _ := by push_cast; ring
  have hvZ := Binary13.dD.agj χ (10*H) z hσ₀.le
  have hRU := Binary13.Bc.Ostmann.Dirichlet.RU χ hχ hσ₀
    (show 1 ≤ (2:ℕ)^(10*H) from Nat.one_le_pow _ _ (by decide))
  have htail := hRU.trans (small_odd_dyadic_remainder_le_one hH hq hσ hnorm)
  have hN' : (N:ℝ) ≤ 10*(H:ℝ) := by exact_mod_cast hNP
  calc
    _ ≤ ‖χ.LFunction z-Binary13.Bc.Ostmann.Dirichlet.vZ χ (2^(10*H)) z‖ +
        ‖Binary13.Bc.Ostmann.Dirichlet.vZ χ (2^(10*H)) z‖ := norm_le_norm_sub_add _ _
    _ ≤ 1+((N:ℝ)*(2:ℝ)^201+60*(H:ℝ)+1) := by
      exact add_le_add htail (hvZ.trans (add_le_add hpoly le_rfl))
    _ ≤ 1+(10*(H:ℝ)*(2:ℝ)^201+60*(H:ℝ)+1) := by
      gcongr
    _ ≤ _ := by
      have hH' : (1:ℝ) ≤ H := by exact_mod_cast hH
      calc
        _ = ((10*(2:ℝ)^201+60)*(H:ℝ))+2 := by ring
        _ ≤ ((10*(2:ℝ)^201+60)*(H:ℝ))+2*(H:ℝ) := by
          exact add_le_add le_rfl (by linarith only [hH'])
        _ = _ := by ring

end PacketSmallRadical

end

section

namespace PacketSmallRadical

/- Convert the moment estimate to an explicit dyadic saving. The expression
\((10K+1)K\) is the moment order Vp K in the verified input. -/
set_option maxHeartbeats 2500000 in
theorem smallOddWeylDecay {R k K : ℕ} (hK : 128 ≤ K) (hk : K ^ 8 ≤ k)
    (hR : R + 32 ≤ K) :
    let r := (10 * K + 1) * K
    (R + K + 32 : ℝ)^6 * (2 : ℝ)^((-(k : ℝ) * (K : ℝ) / 300) / ((2 * r * r : ℕ) : ℝ))
      ≤ 1 / (2 : ℝ)^(20 * K) := by
  let r := (10 * K + 1) * K
  change (R + K + 32 : ℝ)^6 *
    (2 : ℝ)^((-(k : ℝ) * (K : ℝ) / 300) / ((2 * r * r : ℕ) : ℝ))
      ≤ 1 / (2 : ℝ)^(20 * K)
  have hPref : (R + K + 32 : ℝ) ≤ (2 : ℝ)^K := by
    exact_mod_cast smallOddMomentPrefactor_le_pow hR
  have hPrefPow : (R + K + 32 : ℝ)^6 ≤ (2 : ℝ)^((6 : ℝ) * K) := by
    calc
      _ ≤ ((2 : ℝ)^K)^6 := pow_le_pow_left₀ (by positivity) hPref 6
      _ = _ := by
        rw [← pow_mul, Nat.mul_comm K 6]
        rw [show (6 : ℝ) * (K : ℝ) = ((6 * K : ℕ) : ℝ) by simp, Real.rpow_natCast]
  have hr : 0 < r := Nat.mul_pos (by omega) (by omega)
  have hden : (0 : ℝ) < ((2 * r * r : ℕ) : ℝ) := by positivity
  have hConst : (7800 : ℝ) * ((2 * r * r : ℕ) : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (show 7800 * (2 * r * r) ≤ k from smallOddMomentExponent_le_k hK hk)
  have hExp : (-(k : ℝ) * (K : ℝ) / 300) / ((2 * r * r : ℕ) : ℝ) ≤
      -(26 * (K : ℝ)) := by
    apply (div_le_iff₀ hden).2
    have hMul := mul_le_mul_of_nonneg_right hConst (Nat.cast_nonneg (α := ℝ) K)
    nlinarith only [hMul]
  calc
    _ ≤ (2 : ℝ)^((6 : ℝ) * K) * (2 : ℝ)^(-(26 * (K : ℝ))) :=
      mul_le_mul hPrefPow (Real.rpow_le_rpow_of_exponent_le (by norm_num) hExp)
        (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show (6 : ℝ) * K + -(26 * (K : ℝ)) = -(20 * (K : ℝ)) by ring]
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        show (20 : ℝ) * (K : ℝ) = ((20 * K : ℕ) : ℝ) by simp,
        Real.rpow_natCast, one_div]

end PacketSmallRadical

end

section

namespace PacketSmallRadical

open Finset Polynomial
open scoped BigOperators

set_option maxHeartbeats 2500000 in
private theorem v5_eq_shiftedPostnikovPolynomial
    (k s K A : ℕ) (b z : ℤ) :
    Binary13.dD.v5 k s K A b (b*z) =
      shiftedPostnikovPolynomial (Binary13.dD.jU k s) k K s A b z := by
  unfold Binary13.dD.v5 shiftedPostnikovPolynomial
  rw [Finset.Ico_add_one_right_eq_Icc]
  simp only [Nat.cast_pow, Nat.cast_ofNat, Int.cast_mul]

/- Put the verified Postnikov identity in the polynomial coordinates of the
    quantitative progression bound for every residue class. -/
set_option maxHeartbeats 2500000 in
theorem small_odd_shiftedPostnikov_character_formula
    {k s K d : ℕ} (hs : 2 ≤ s) (hsk : s < k) (hK : K ≤ 2^k)
    (hbudget : k ≤ (s-1)*(K+1)+1) (hd : Odd d)
    (χ : DirichletCharacter ℂ (2^k*d)) (hχ : χ.IsPrimitive) (start : ℕ) :
    ∃ (A : ℕ) (b : ℤ), Odd A ∧ Odd b ∧ ∀ z w : ℤ,
      χ (((start:ℤ)+2^s*(d:ℤ)*(z+w):ℤ):ZMod (2^k*d)) =
        χ (start:ZMod (2^k*d)) * (AddCircle.toCircle
          (((shiftedPostnikovPolynomial (Binary13.dD.jU k s) k K s A b z).eval
            (w:ℝ):ℝ):UnitAddCircle):ℂ) := by
  by_cases hunit : IsUnit (start:ZMod (2^k*d))
  · have hunit' : IsUnit (((start:ℤ)):ZMod (2^k*d)) := by
      simpa only [Int.cast_natCast] using hunit
    obtain ⟨A,b,hA,hb,hphase⟩ := Binary13.dD.ayB k s K d hs hsk hK hbudget hd χ hχ
      (start:ℤ) hunit'
    refine ⟨A,b,hA,hb,?_⟩
    intro z w
    have h := hphase z w
    rw [v5_eq_shiftedPostnikovPolynomial] at h
    simpa only [Int.cast_natCast,OAI.dL.gR.character] using h
  · refine ⟨1,1,by decide,by decide,?_⟩
    intro z w
    have hshift : ¬IsUnit (((start:ℤ)+2^s*(d:ℤ)*(z+w):ℤ):ZMod (2^k*d)) := by
      intro h
      have h₀ := (Binary13.dD.aje k s d (by omega) (by omega) (start:ℤ) (z+w)).mp h
      exact hunit (by simpa only [Int.cast_natCast] using h₀)
    rw [χ.map_nonunit hshift, χ.map_nonunit hunit, zero_mul]

set_option maxHeartbeats 2500000 in
private noncomputable def largeConductorGrowthConstant : ℝ :=
  10*(2:ℝ)^201+62

/- The character bound for the large dyadic exponent is uniform over
    primitive characters with odd part bounded by a fixed power of H. -/
set_option maxHeartbeats 2500000 in
theorem norm_LFunction_le_large_small_odd_conductor (B : ℕ) :
    ∃ H₀ : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ H k d : ℕ, H₀ ≤ H → Odd d → d ≤ H^B →
      smallOddDegree H ^ 8 ≤ k → 2^k*d ≤ 2^H →
      ∀ [NeZero (2^k*d)] (χ : DirichletCharacter ℂ (2^k*d)),
        χ.IsPrimitive → χ ≠ 1 → ∀ z : ℂ,
          1-(smallOddDegree H:ℝ)/(H:ℝ) ≤ z.re → z.re ≤ 2 → |z.im| ≤ (2:ℝ)^H →
          ‖χ.LFunction z‖ ≤ C*(H:ℝ) := by
  obtain ⟨R₀,hBlock⟩ := postnikov_progression_block_exists_bound
  let J := max 8 (max (R₀+32) (32*B))
  refine ⟨2^(32*J),largeConductorGrowthConstant,?_,?_⟩
  · unfold largeConductorGrowthConstant
    positivity
  intro H k d hH hOdd hd hk hq inst χ hχP hχ z hRe hRe' him
  let K := smallOddDegree H
  let s := smallOddPostnikovLevel k K
  let N := smallOddHeadCutoff H K
  have hJ₈ : 8 ≤ J := le_max_left _ _
  have hJ_R : R₀+32 ≤ J := (le_max_left _ (32*B)).trans (le_max_right 8 _)
  have hJ_B : 32*B ≤ J := (le_max_right (R₀+32) _).trans (le_max_right 8 _)
  have hKmain : 2^J ≤ K := smallOddDegree_ge hH
  have hK₂₅₆ : 256 ≤ K := calc
    _ = (2:ℕ)^8 := by decide
    _ ≤ 2^J := Nat.pow_le_pow_right (by decide) hJ₈
    _ ≤ _ := hKmain
  have hK₁₂₈ : 128 ≤ K := by omega
  have hK₂₄₀ : 240 ≤ K := by omega
  have hR : R₀+32 ≤ K := (hJ_R.trans Nat.lt_two_pow_self.le).trans hKmain
  have hH' : 0 < H := (Nat.pow_pos (by decide : 0 < (2:ℕ))).trans_le hH
  have hHB : 2^(32*max 7 (32*B)) ≤ H :=
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
      (Nat.mul_le_mul_left 32 (max_le (by omega) hJ_B))).trans hH
  have hd₀ : 0 < d := hOdd.pos
  have hds : d ≤ 2^s := smallOddOddPart_le_pow_level hd hHB hk
  have hkH : k ≤ H := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    ((Nat.le_mul_of_pos_right (2^k) hd₀).trans hq)
  have hk₀ : 72 ≤ k := by
    have hKk : K ≤ k := (show K ≤ K^8 from by
      simpa only [pow_one] using
        Nat.pow_le_pow_right (by omega : 0 < K) (by decide : 1 ≤ (8:ℕ))).trans hk
    omega
  obtain ⟨_,hsTwenty,hsLarge,hsK,hkScale⟩ := smallOddPostnikovLevel_bounds hK₁₂₈ hk
  have hsLarge' : 8*K+2 ≤ Binary13.dD.gP k K := hsLarge
  obtain ⟨hs,hsk,hKpow,_,hbudget,_,_⟩ := Binary13.dD.JE k K (by omega) hsLarge'
  obtain ⟨hH₁,hKH,hHcut,hHead,hN⟩ := smallOddHeadCutoff_bounds hK₁₂₈
    (smallOddDegree_bounds hH').1
  have hVp : OAI.V2.Vp K ≤ 2^(k/100) := smallOddMomentOrder_le hK₁₂₈ hk
  let E := (R₀+K+32:ℝ)^6 * (2:ℝ)^((-(k:ℝ)*(K:ℝ)/300)/
    ((2*OAI.V2.Vp K*OAI.V2.Vp K:ℕ):ℝ))
  have hE : E ≤ 1/(2:ℝ)^(20*K) := smallOddWeylDecay hK₁₂₈ hk hR
  have htwok : 20*K ≤ 2*k :=
    hsTwenty.trans ((show s < k from hsk).le.trans (by omega))
  unfold largeConductorGrowthConstant
  apply norm_LFunction_le_of_dyadic_interval_decay χ hχ z hH₁ hKH hHead hN hq hRe hRe' him
  intro X hX D hDX
  apply norm_twistedCharacterInterval_le_dyadic_decay χ z.im E (by omega) hd₀
    (by positivity) hsK hkH hHcut hds hX hDX hE hsTwenty htwok
  intro start hstart
  have hstart' : (2:ℝ)^N ≤ start := hX.trans (by exact_mod_cast hstart)
  have hP := hBlock (Binary13.dD.jU k s) k K s H N d start ((2^s:ℕ)^3) z.im
    hk₀ hK₂₄₀ (by omega) hsK hkScale hVp hkH hHcut hds hstart' him
    (fun i hi => Binary13.dD.TE k s i (by omega)
      (mem_Icc.mp hi).1 ((mem_Icc.mp hi).2.trans hKpow))
    (fun i hi => Binary13.dD.RZ k s i (by omega)
      (mem_Icc.mp hi).1 ((mem_Icc.mp hi).2.trans hKpow))
    χ (small_odd_shiftedPostnikov_character_formula hs hsk hKpow hbudget hOdd χ hχP start)
  have hLen : (((2^s:ℕ)^3:ℕ):ℝ) = (((2^s:ℕ):ℝ)^3) := Nat.cast_pow _ _
  rw [hLen] at hP
  exact hP

end PacketSmallRadical

end

section

namespace PacketSmallRadical

/- In the low dyadic exponent branch, the radius used for the disk keeps
    both conductor growth and the high-height growth exponent bounded. -/
set_option maxHeartbeats 2500000 in
theorem small_odd_low_conductor_scales
    (H k d B : ℕ) (hH : 0 < H) (hK : 3 ≤ smallOddDegree H)
    (hk : k < smallOddDegree H ^ 8) (hd₀ : 0 < d) (hd : d ≤ H^B) :
    let r := (smallOddDegree H:ℝ)/(H:ℝ)
    0 ≤ r ∧ r ≤ 1/3 ∧ ((2^k*d:ℕ):ℝ)^r ≤ Real.exp (1+64*(B:ℝ)) ∧
      r^(3/2:ℝ)*(H:ℝ) ≤ 1 := by
  let K := smallOddDegree H
  let q := 2^k*d
  let r := (K:ℝ)/(H:ℝ)
  change 0 ≤ r ∧ r ≤ 1/3 ∧ (q:ℝ)^r ≤ Real.exp (1+64*(B:ℝ)) ∧
    r^(3/2:ℝ)*(H:ℝ) ≤ 1
  have hK₀ : 0 < K := by omega
  have hK'₀ : (0:ℝ) < K := by exact_mod_cast hK₀
  have hd'₀ : (0:ℝ) < d := by exact_mod_cast hd₀
  have hH'₀ : (0:ℝ) < H := by exact_mod_cast hH
  have hq₀ : 0 < q := Nat.mul_pos (by positivity) hd₀
  have hq'₀ : (0:ℝ) < q := by exact_mod_cast hq₀
  have hr : 0 ≤ r := div_nonneg hK'₀.le hH'₀.le
  have hp (j : ℕ) (hj : j ≤ 32) : (K:ℝ)^j ≤ (H:ℝ) := by
    exact_mod_cast (Nat.pow_le_pow_right hK₀ hj).trans (smallOddDegree_bounds hH).1
  have hrOneThird : r ≤ 1/3 := by
    have hKK : (3:ℝ)*(K:ℝ) ≤ (K:ℝ)^2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hK) hK'₀.le
    have h3 := hKK.trans (hp 2 (by decide))
    exact (div_le_iff₀ hH'₀).mpr (by linarith only [h3])
  have hlogH : Real.log H ≤ 64*(K:ℝ) := by
    have hupper : (H:ℝ) ≤ (2*(K:ℝ))^32 := by
      exact_mod_cast (smallOddDegree_bounds hH).2.le
    have hl := Real.log_le_log hH'₀ hupper
    rw [Real.log_pow] at hl
    norm_num only [Nat.cast_ofNat] at hl
    have hlog2K := Real.log_le_sub_one_of_pos (show (0:ℝ)<2*(K:ℝ) by positivity)
    linarith only [hl, hlog2K]
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    linarith only [h]
  have hlogd : Real.log d ≤ (B:ℝ)*Real.log H := by
    have h := Real.log_le_log hd'₀ (show (d:ℝ)≤(H:ℝ)^B by exact_mod_cast hd)
    rwa [Real.log_pow] at h
  have hlogq : Real.log q ≤ (K:ℝ)^8+64*(B:ℝ)*(K:ℝ) := by
    have hlogq_eq : Real.log q = (k:ℝ)*Real.log 2 + Real.log d := by
      dsimp only [q]
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        Real.log_mul (by positivity) hd'₀.ne', Real.log_pow]
    have hklog : (k:ℝ)*Real.log 2 ≤ (K:ℝ)^8 := by
      calc
        _ ≤ (k:ℝ)*1 := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
        _ ≤ _ := by simpa only [mul_one] using (show (k:ℝ) ≤ (K:ℝ)^8 by exact_mod_cast hk.le)
    have hdlog := hlogd.trans (mul_le_mul_of_nonneg_left hlogH (Nat.cast_nonneg (α:=ℝ) B))
    linarith only [hlogq_eq, hklog, hdlog]
  have hKlog : (K:ℝ)*Real.log q ≤ (1+64*(B:ℝ))*(H:ℝ) := by
    calc
      _ ≤ (K:ℝ)*((K:ℝ)^8+64*(B:ℝ)*(K:ℝ)) :=
        mul_le_mul_of_nonneg_left hlogq hK'₀.le
      _ = (K:ℝ)^9+(64*(B:ℝ))*(K:ℝ)^2 := by ring
      _ ≤ (H:ℝ)+(64*(B:ℝ))*(H:ℝ) := by
        exact add_le_add (hp 9 (by decide)) (mul_le_mul_of_nonneg_left (hp 2 (by decide)) (by positivity))
      _ = _ := by ring
  have hQr : (q:ℝ)^r ≤ Real.exp (1+64*(B:ℝ)) := by
    rw [Real.rpow_def_of_pos hq'₀]
    apply Real.exp_le_exp.mpr
    have h := (div_le_iff₀ hH'₀).mpr hKlog
    convert h using 1
    dsimp only [r]
    ring
  have hr3 : r^3 ≤ (1/(H:ℝ))^2 := by
    dsimp only [r]
    rw [div_pow, div_pow, one_pow]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    calc
      _ ≤ (H:ℝ)*(H:ℝ)^2 := mul_le_mul_of_nonneg_right (hp 3 (by decide)) (by positivity)
      _ = _ := by ring
  have hRE : r^(3/2:ℝ) ≤ 1/(H:ℝ) := by
    calc
      _ = (r^3)^(1/2:ℝ) := by rw [← Real.rpow_natCast_mul hr]; congr 1; norm_num
      _ ≤ ((1/(H:ℝ))^2)^(1/2:ℝ) := Real.rpow_le_rpow (by positivity) hr3 (by norm_num)
      _ = _ := by rw [← Real.rpow_natCast_mul (by positivity)]; norm_num
  exact ⟨hr,hrOneThird,hQr,(le_div_iff₀ hH'₀).mp hRE⟩

end PacketSmallRadical

end

section

namespace PacketSmallRadical

open Finset
open scoped BigOperators

set_option maxHeartbeats 2500000 in
theorem norm_dirichlet_truncation_le_harmonic
    {q : ℕ} (χ : DirichletCharacter ℂ q) (M : ℕ) {r : ℝ} {z : ℂ}
    (hr : 0 ≤ r) (hσ : 1-r ≤ z.re) :
    ‖∑ n∈Icc 1 M, χ (n:ZMod q)*(n:ℂ)^(-z)‖ ≤ (M:ℝ)^r*(1+Real.log (M:ℝ)) := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ n∈Icc 1 M, (M:ℝ)^r*(n:ℝ)⁻¹ := by
      apply sum_le_sum
      intro n hn
      have hn₁ : 1 ≤ n := (mem_Icc.mp hn).1
      have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn₁
      have hn₀ : 0 < n := hn₁
      have hnR₀ : (0:ℝ) < n := zero_lt_one.trans_le hnR
      have hnM : (n:ℝ) ≤ M := by exact_mod_cast (mem_Icc.mp hn).2
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hn₀, Complex.neg_re]
      calc
        _ ≤ (n:ℝ)^(-z.re) :=
          mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (χ.norm_le_one _)
        _ ≤ (n:ℝ)^(r+(-1)) := Real.rpow_le_rpow_of_exponent_le hnR (by linarith only [hσ])
        _ = (n:ℝ)^r*(n:ℝ)⁻¹ := by rw [Real.rpow_add hnR₀, Real.rpow_neg_one]
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hnR₀.le hnM hr) (by positivity)
    _ = (M:ℝ)^r * (harmonic M:ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log M) (by positivity)

/- For bounded height, the truncation at (q^2) has a logarithmic head
    and a bounded remainder. The premise is the explicit estimate of
    `Binary13.Bc.Ostmann.Dirichlet.RU` at this cutoff. -/
set_option maxHeartbeats 2500000 in
theorem norm_low_height_le_of_truncation_remainder
    {q : ℕ} (χ : DirichletCharacter ℂ q) {r T : ℝ} {z w : ℂ}
    (hq : 0 < q) (hr : 0 ≤ r) (hσ : 1-r ≤ z.re)
    (hσ₁ : (1:ℝ)/2 ≤ z.re) (hσ₂ : z.re ≤ 2) (him : |z.im| ≤ T)
    (hR : ‖w - ∑ n∈Icc 1 (q^2), χ (n:ZMod q)*(n:ℂ)^(-z)‖ ≤
        (q:ℝ)*(1+‖z‖/z.re)*((q^2:ℕ):ℝ)^(-z.re)) :
    ‖w‖ ≤ ((q:ℝ)^2)^r*(1+2*Real.log (q:ℝ))+(5+2*T) := by
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hT : 0 ≤ T := (abs_nonneg _).trans him
  have hσ₀ : 0 < z.re := (by norm_num : (0:ℝ)<1/2).trans_le hσ₁
  have hnorm : ‖z‖ ≤ 2+T := by
    have h := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_nonneg hσ₀.le] at h
    linarith only [h, hσ₂, him]
  have hterm : 1+‖z‖/z.re ≤ 5+2*T := by
    have hd : ‖z‖/z.re ≤ 2*‖z‖ := calc
      _ ≤ ‖z‖/(1/2:ℝ) :=
        div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hσ₁
      _ = _ := by ring
    linarith only [hd, hnorm]
  have hpow : ((q^2:ℕ):ℝ)^(-z.re) ≤ (q:ℝ)⁻¹ := by
    have hq₁ : (1:ℝ) ≤ q := by exact_mod_cast (show 1≤q from hq)
    have hbase : (1:ℝ) ≤ ((q^2:ℕ):ℝ) := by rw [Nat.cast_pow]; exact one_le_pow₀ hq₁
    calc
      _ ≤ ((q^2:ℕ):ℝ)^(-(1/2:ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hbase (neg_le_neg hσ₁)
      _ = (q:ℝ)^(-1:ℝ) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast_mul hqR.le]
        congr 1
        norm_num
      _ = _ := Real.rpow_neg_one _
  have htail : ‖w - ∑ n∈Icc 1 (q^2), χ (n:ZMod q)*(n:ℂ)^(-z)‖ ≤ 5+2*T := by
    refine hR.trans ?_
    calc
      _ ≤ (q:ℝ)*(5+2*T)*(q:ℝ)⁻¹ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hterm hqR.le) hpow (by positivity) (by positivity)
      _ = _ := by field_simp
  have hhead := norm_dirichlet_truncation_le_harmonic χ (q^2) hr hσ
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hhead
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add htail hhead).trans_eq (add_comm _ _))

end PacketSmallRadical

end

section

namespace PacketSmallRadical

/- For the low dyadic exponent, the conductor loss remains bounded on
    the disk strip. Large height uses the Hurwitz zeta estimate, and
    bounded height uses the truncation at `q^2`. -/
set_option maxHeartbeats 2500000 in
theorem norm_LFunction_le_small_dyadic_part_conductor (B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ H k d : ℕ, 0 < H → 3 ≤ smallOddDegree H →
      k < smallOddDegree H ^ 8 → 0 < d → d ≤ H^B → 2^k*d ≤ 2^H →
      ∀ [NeZero (2^k*d)] (χ : DirichletCharacter ℂ (2^k*d)), χ ≠ 1 →
        ∀ z : ℂ, 1-(smallOddDegree H:ℝ)/(H:ℝ) ≤ z.re →
          z.re ≤ 2 → |z.im| ≤ (2:ℝ)^H →
          ‖χ.LFunction z‖ ≤ C*(H:ℝ)^7 := by
  obtain ⟨A,hA,hHC⟩ := AG.aHC
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  let eB := Real.exp (1+64*(B:ℝ))
  let C₁ := eB*(A*(2:ℝ)^7*Real.exp (10^9)+2)
  let C₂ := 3*eB^2+5+2*Real.exp 100
  have hC₁ : 0 < C₁ := by unfold C₁ eB; positivity
  have hC₂ : 0 < C₂ := by unfold C₂ eB; positivity
  refine ⟨C₁+C₂,add_pos hC₁ hC₂,?_⟩
  intro H k d hH hK hk hd₀ hd hq inst χ hχ z hre hre' him
  let K := smallOddDegree H
  let r := (K:ℝ)/(H:ℝ)
  let q := 2^k*d
  have hq₀ : 0 < q := Nat.mul_pos (by positivity) hd₀
  have hqR₀ : (0:ℝ) < q := by exact_mod_cast hq₀
  have hH₁ : (1:ℝ) ≤ H := by exact_mod_cast (show 1≤H from hH)
  have hHpow : (H:ℝ) ≤ (H:ℝ)^7 := by
    simpa only [pow_one] using pow_le_pow_right₀ hH₁ (show (1:ℕ)≤7 by decide)
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    linarith only [h]
  have hqR : (q:ℝ) ≤ (2:ℝ)^H := by exact_mod_cast hq
  have hlogq : Real.log q ≤ H := by
    have h := Real.log_le_log hqR₀ hqR
    rw [Real.log_pow] at h
    exact h.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (α:=ℝ) H))
  obtain ⟨hr₀,hr₁,hQr,hrH⟩ := small_odd_low_conductor_scales H k d B hH hK hk hd₀ hd
  have hσ : 1-r ≤ z.re := hre
  by_cases hhi : Real.exp 100 ≤ |z.im|
  · let L := Real.log |z.im|
    have him₀ : 0 < |z.im| := (Real.exp_pos _).trans_le hhi
    have hL₁ : 100 ≤ L := by
      have h := Real.log_le_log (Real.exp_pos 100) hhi
      rwa [Real.log_exp] at h
    have hLH : L ≤ H := by
      have h := Real.log_le_log him₀ him
      rw [Real.log_pow] at h
      exact h.trans (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (α:=ℝ) H))
    have hLexp : |z.im| = Real.exp L := (Real.exp_log him₀).symm
    have hh := hHC L hL₁ q χ z r hr₀ hr₁ hσ hre' hLexp
    have hExp : Real.exp ((10^9:ℝ)*r^(3/2:ℝ)*L) ≤ Real.exp (10^9) := by
      apply Real.exp_le_exp.mpr
      have hrL : r^(3/2:ℝ)*L ≤ 1 :=
        (mul_le_mul_of_nonneg_left hLH (Real.rpow_nonneg hr₀ _)).trans hrH
      rw [mul_assoc]
      exact mul_le_of_le_one_right (by positivity) hrL
    have hLpow : (L+1)^7 ≤ (2*(H:ℝ))^7 :=
      pow_le_pow_left₀ (by linarith only [hL₁]) (by linarith only [hLH,hH₁]) _
    have hleft : A*(L+1)^7*Real.exp ((10^9:ℝ)*r^(3/2:ℝ)*L) ≤
        (A*(2:ℝ)^7*Real.exp (10^9))*(H:ℝ)^7 := by
      calc
        _ ≤ A*(2*(H:ℝ))^7*Real.exp (10^9) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hLpow hA₀) hExp
            (Real.exp_pos _).le (by positivity)
        _ = _ := by rw [mul_pow]; ring
    have hright : 1+Real.log (q:ℝ) ≤ 2*(H:ℝ)^7 :=
      (show 1+Real.log (q:ℝ) ≤ 2*(H:ℝ) by linarith only [hH₁,hlogq]).trans
        (mul_le_mul_of_nonneg_left hHpow (by norm_num))
    calc
      _ ≤ (q:ℝ)^r*(A*(L+1)^7*Real.exp ((10^9:ℝ)*r^(3/2:ℝ)*L)+1+Real.log (q:ℝ)) := hh
      _ ≤ (q:ℝ)^r*((A*(2:ℝ)^7*Real.exp (10^9)+2)*(H:ℝ)^7) := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hqR₀.le _)
        calc
          _ = _ + (1+Real.log (q:ℝ)) := by ring
          _ ≤ _ := (add_le_add hleft hright).trans_eq (by ring)
      _ ≤ C₁*(H:ℝ)^7 := by
        rw [show C₁*(H:ℝ)^7 = eB*((A*(2:ℝ)^7*Real.exp (10^9)+2)*(H:ℝ)^7) by
          dsimp only [C₁]; ring]
        exact mul_le_mul_of_nonneg_right hQr (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₂.le) (by positivity)
  · have him' : |z.im| ≤ Real.exp 100 := (lt_of_not_ge hhi).le
    have hσ₁ : (1:ℝ)/2 ≤ z.re := by linarith only [hσ,hr₁]
    have hσ₀ : 0 < z.re := (by norm_num : (0:ℝ)<1/2).trans_le hσ₁
    have hRU := Binary13.Bc.Ostmann.Dirichlet.RU χ hχ hσ₀
      (show 1≤q^2 from Nat.one_le_pow 2 q (by omega))
    have hSmall := norm_low_height_le_of_truncation_remainder χ hq₀ hr₀ hσ hσ₁ hre' him'
      (by simpa only [Binary13.Bc.Ostmann.Dirichlet.vZ] using hRU)
    have hQ : ((q:ℝ)^2)^r ≤ eB^2 := by
      calc
        _ = (q:ℝ)^((2:ℝ)*r) := (Real.rpow_natCast_mul hqR₀.le 2 r).symm
        _ = ((q:ℝ)^r)^2 := by
          simpa only [Nat.cast_ofNat, mul_comm (2:ℝ) r] using
            Real.rpow_mul_natCast hqR₀.le r 2
        _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hqR₀.le _) hQr _
    have hsum : 1+2*Real.log (q:ℝ) ≤ 3*(H:ℝ) := by linarith only [hlogq,hH₁]
    calc
      _ ≤ _ := hSmall
      _ ≤ eB^2*(3*(H:ℝ))+(5+2*Real.exp 100) := by
        apply add_le_add _ le_rfl
        calc
          _ ≤ ((q:ℝ)^2)^r*(3*(H:ℝ)) :=
            mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg (by positivity) _)
          _ ≤ _ := mul_le_mul_of_nonneg_right hQ (by positivity)
      _ ≤ eB^2*(3*(H:ℝ))+(5+2*Real.exp 100)*(H:ℝ) := by
        exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hH₁)
      _ = C₂*(H:ℝ) := by dsimp only [C₂]; ring
      _ ≤ C₂*(H:ℝ)^7 := mul_le_mul_of_nonneg_left hHpow hC₂.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁.le) (by positivity)

end PacketSmallRadical

end

section

namespace PacketSmallRadical

/- A uniform primitive-character bound on the small-odd-part strip. -/
set_option maxHeartbeats 2500000 in
theorem norm_LFunction_le_small_odd_primitive (B : ℕ) :
    ∃ H₀ : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ H q : ℕ, H₀ ≤ H → q ≤ 2^H →
      ordCompl[2] q ≤ H^B →
      ∀ [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ≠ 1 →
        ∀ z : ℂ, 1-(smallOddDegree H:ℝ)/(H:ℝ) ≤ z.re →
          z.re ≤ 2 → |z.im| ≤ (2:ℝ)^H → ‖χ.LFunction z‖ ≤ C*(H:ℝ)^7 := by
  obtain ⟨Hlarge,Clarge,hClarge,hLarge⟩ := norm_LFunction_le_large_small_odd_conductor B
  obtain ⟨Csmall,hCsmall,hSmall⟩ := norm_LFunction_le_small_dyadic_part_conductor B
  let Hbasic : ℕ := 2^(32*2)
  refine ⟨max Hlarge Hbasic,Clarge+Csmall,add_pos hClarge hCsmall,?_⟩
  intro H q hH hq hd inst χ hχP hχ z hRe hRe' hIm
  have hlargeH : Hlarge ≤ H := (le_max_left Hlarge Hbasic).trans hH
  have hbasicH : Hbasic ≤ H := (le_max_right Hlarge Hbasic).trans hH
  have hHbasic : 0 < Hbasic := Nat.pow_pos (by decide : 0 < (2:ℕ))
  have hH₀ : 0 < H := hHbasic.trans_le hbasicH
  have hH₁ : (1:ℝ) ≤ H := by exact_mod_cast (show 1≤H from hH₀)
  have hK : 3 ≤ smallOddDegree H :=
    (by decide : 3 ≤ (2:ℕ)^2).trans (smallOddDegree_ge (J := 2) hbasicH)
  obtain ⟨k,d,hOdd,hqd⟩ := Nat.exists_eq_two_pow_mul_odd (NeZero.ne q)
  subst q
  rw [Nat.ordCompl_pow_mul_of_not_dvd k Nat.prime_two hOdd.not_two_dvd_nat] at hd
  by_cases hk : smallOddDegree H ^ 8 ≤ k
  · have h := hLarge H k d hlargeH hOdd hd hk hq χ hχP hχ z hRe hRe' hIm
    have hHpow : (H:ℝ) ≤ (H:ℝ)^7 := by
      simpa only [pow_one] using pow_le_pow_right₀ hH₁ (show (1:ℕ)≤7 by decide)
    calc
      _ ≤ Clarge*(H:ℝ) := h
      _ ≤ Clarge*(H:ℝ)^7 := mul_le_mul_of_nonneg_left hHpow hClarge.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCsmall.le) (by positivity)
  · have h := hSmall H k d hH₀ hK (lt_of_not_ge hk) hOdd.pos hd hq χ hχ z hRe hRe' hIm
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hClarge.le) (by positivity))

end PacketSmallRadical

end

section

namespace PacketSmallOddResidual

open Filter
open PacketCanonicalDiscrepancy (cutoff)
open PacketResidualPrincipal (poleOddPart poleLog poleCutoff_le)
open PacketSmallRadical
open scoped Topology

set_option maxHeartbeats 2500000 in
theorem eventually_primitive_growth (B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      growthOnLowStrip n B 7 C (fun _ χ => χ.IsPrimitive) := by
  obtain ⟨H₀,C,hC,hGrowth⟩ := norm_LFunction_le_small_odd_primitive B
  refine ⟨C,hC,?_⟩
  have hEventually := (tendsto_atTop.1 smallOddHeight_tendsto) (H₀ : ℝ)
  filter_upwards [eventually_ge_atTop (2 : ℕ),hEventually] with n hn hH
  have hH₀ : H₀ ≤ smallOddHeight n := by exact_mod_cast hH
  intro q _ hq hOdd χ hχ hPrim s hlo hhi him
  have hqN : q ≤ n := hq.trans (poleCutoff_le n (by omega))
  have hU : poleLog n ≤ smallOddHeight n := by
    change Nat.log 2 (n+2) ≤ 8*Nat.log 2 (n+2)
    omega
  have hOddH : ordCompl[2] q ≤ smallOddHeight n ^ B :=
    hOdd.trans (Nat.pow_le_pow_left hU B)
  have hImH : (4*(n : ℝ)) ≤ (2 : ℝ)^(smallOddHeight n) := by
    have hNat : 4*n ≤ 2^(smallOddHeight n) :=
      (show 4*n ≤ 4*n+2 by omega).trans (smallOddHeight_covers_strip hn)
    exact_mod_cast hNat
  exact hGrowth (smallOddHeight n) q hH₀ (smallOddModulus_le_height hn hqN) hOddH
    χ hPrim hχ s hlo hhi (him.trans hImH)

end PacketSmallOddResidual

end

section

/-!
# The near-one strip for primitive principal and quadratic characters

The Vinogradov–Korobov comparison is adapted from the Apache-2.0 module
`Conjectures.Goldbach.BeaumontOneSidedHoleCluster` (#3797,
`8bfe19108d545d9845e3d60d950fbfdecd038435`).
The underlying Vinogradov–Korobov estimates are imported through
`Conjectures.Goldbach.DyadicCellShortPrimeFloor` (#3746).
For bounded-height nonprincipal characters the proof applies the
line lower bound and derivative estimate from
`Conjectures.Goldbach.EstermannAlmostAllPolylog` (#3615).
-/

namespace PacketSmallOddPrincipalQuadratic

open Complex DirichletCharacter Filter
open scoped Topology

/- The numerical VK width dominates every prescribed logarithmic saving,
uniformly over any fixed polylogarithmic conductor range. -/
set_option maxHeartbeats 2500000 in
theorem vk_width_polylog (A K : ℕ) (c : ℝ) (hc : 0<c) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀≤X → ∀ q H : ℝ,
      1≤q → q≤(Real.log X)^K → 1≤H → H≤4*Real.log X →
      V1l.V2j A X≤c*H^(-(2/3:ℝ))/(1+Real.log q+Real.log H) := by
  have hk : 0<(K:ℝ)+1 := by positivity
  obtain ⟨X₀,hcut⟩ := Vjs.V1vq A (c/((K:ℝ)+1)) (div_pos hc hk)
  have hLcut := Real.tendsto_log_atTop.eventually_ge_atTop (1:ℝ)
  have he : ∀ᶠ X : ℝ in atTop, ∀ q H : ℝ,
      1≤q → q≤(Real.log X)^K → 1≤H → H≤4*Real.log X →
      V1l.V2j A X≤c*H^(-(2/3:ℝ))/(1+Real.log q+Real.log H) := by
    filter_upwards [eventually_ge_atTop X₀,hLcut] with X hX hL
    intro q H hq hqL hH hHL
    let L := Real.log X
    have hL' : 1≤L := hL
    have hLp : 0<L := zero_lt_one.trans_le hL'
    have hLold : L≤2*L^24 := by
      have hp : 1≤L^23 := one_le_pow₀ hL'
      have hm := mul_le_mul_of_nonneg_left hp hLp.le
      nlinarith only [hm,hLp,show L*L^23=L^24 by ring]
    have hb := hcut X hX L H hL' hLold hH hHL
    have hlogq : Real.log q≤(K:ℝ)*Real.log L := by
      calc
        _ ≤ Real.log (L^K) := Real.log_le_log (by linarith) hqL
        _ = _ := by rw [Real.log_pow]
    have hlogL : 0≤Real.log L := Real.log_nonneg hL'
    have hlogH : 0≤Real.log H := Real.log_nonneg hH
    have hden : 1+Real.log q+Real.log H ≤
        ((K:ℝ)+1)*(1+Real.log L+Real.log H) := by
      nlinarith [show 0≤(K:ℝ) by positivity,
        mul_nonneg (show 0≤(K:ℝ) by positivity) hlogH]
    have hdq : 0<1+Real.log q+Real.log H := by
      linarith [Real.log_nonneg hq]
    have hdL : 0<1+Real.log L+Real.log H := by linarith
    apply hb.trans
    rw [show (c/((K:ℝ)+1))*H^(-(2/3:ℝ))/(1+Real.log L+Real.log H) =
        c*H^(-(2/3:ℝ))/(((K:ℝ)+1)*(1+Real.log L+Real.log H)) by
      field_simp]
    exact div_le_div_of_nonneg_left
      (mul_nonneg hc.le (Real.rpow_nonneg (by linarith) _)) hdq hden
  exact eventually_atTop.mp he

/- Actual high character zeros are uniformly outside any fixed
logarithmic-saving strip when the modulus is at most `log(X)^K`. -/
set_option maxHeartbeats 2500000 in
theorem actual_high_zero_gap_polylog (A K : ℕ) :
    ∃ T₀ : ℝ, 0<T₀ ∧ ∃ X₀ : ℝ, ∀ X : ℝ, X₀≤X →
      ∀ (q : ℕ) [NeZero q], (q:ℝ)≤(Real.log X)^K →
      ∀ (χ : DirichletCharacter ℂ q) (z : ℂ),
        T₀≤|z.im| → |z.im|≤X^2 → z.re<1 →
        DirichletCharacter.LFunction χ z=0 → z.re≤1-V1l.V2j A X := by
  obtain ⟨c,C,T₀,hc,hC,hT₀,hstrip⟩ := OAI.Vg.V1bc
  obtain ⟨X₀,hcut⟩ := vk_width_polylog A K c hc
  refine ⟨T₀,hT₀,max X₀ 2,?_⟩
  intro X hX q _ hq χ z ht htX hβ hz
  have hXX : X₀≤X := (le_max_left _ _).trans hX
  have hX2 : 2≤X := (le_max_right _ _).trans hX
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
  obtain ⟨hH,hHX⟩ := Vjs.V1w7 X z.im hX2 htX
  change 1≤OAI.Vg.V96 (2*z.im) at hH
  change OAI.Vg.V96 (2*z.im)≤4*Real.log X at hHX
  have hgap := hcut X hXX (q:ℝ) (OAI.Vg.V96 (2*z.im)) hq1 hq hH hHX
  change V1l.V2j A X≤c*OAI.Vg.V36 (2*z.im)/OAI.Vg.Vcw q (2*z.im) at hgap
  by_contra hb
  have hnear : 1-V1l.V2j A X<z.re := lt_of_not_ge hb
  have hupper : z.re≤1+OAI.Vg.V36 (2*z.im)/16 := by
    have hr : 0≤OAI.Vg.V36 (2*z.im) :=
      Real.rpow_nonneg (by linarith : 0≤OAI.Vg.V96 (2*z.im)) _
    linarith
  have hn := (hstrip q χ z.im z.re ht (by linarith) hupper).1
  have he : (z.re:ℂ)+I*(z.im:ℂ)=z := by apply Complex.ext <;> simp
  rw [he] at hn
  exact hn hz

set_option maxHeartbeats 2500000 in
private theorem regularized_zero_data {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {z : ℂ} (hz : Goldbach.regularizedL χ z = 0) :
    z.re < 1 ∧ χ.LFunction z = 0 := by
  have hz1 : z ≠ 1 := by
    rintro rfl
    exact Goldbach.regularizedL_ne_zero_at_one χ hz
  have hL : χ.LFunction z = 0 := by
    classical
    by_cases hχ : χ = 1
    · subst χ
      have hw : LFunctionTrivChar₁ q z = 0 := by
        simpa only [Goldbach.regularizedL, ite_true] using hz
      rw [LFunctionTrivChar₁, Function.update_of_ne hz1, mul_eq_zero] at hw
      exact hw.resolve_left (sub_ne_zero.mpr hz1)
    · simpa only [Goldbach.regularizedL, ite_eq_right hχ] using hz
  exact ⟨lt_of_not_ge fun h => LFunction_ne_zero_of_one_le_re χ (Or.inr hz1) h hL, hL⟩

set_option maxHeartbeats 2500000 in
private theorem bounded_principal_zero_free (T : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ z : ℂ, |z.im| ≤ T → 1 - δ < z.re →
      Goldbach.regularizedL (1 : DirichletCharacter ℂ 1) z ≠ 0 := by
  classical
  let zeros := GoldbachTwistedMellin.exceptionalZeros (1 : DirichletCharacter ℂ 1) T
  let gaps : Finset ℝ := insert (1/2) (zeros.image fun z => 1 - z.re)
  have hgaps : gaps.Nonempty := Finset.insert_nonempty _ _
  let δ := gaps.min' hgaps
  have hδle : δ ≤ 1/2 :=
    Finset.min'_le gaps (1/2) (by simp [gaps])
  have hδpos : 0 < δ := by
    have hδmem : δ ∈ gaps := Finset.min'_mem gaps hgaps
    rcases Finset.mem_insert.mp hδmem with he | he
    · rw [he]
      norm_num
    · obtain ⟨w, hw, hgap⟩ := Finset.mem_image.mp he
      have hwZero := ((GoldbachTwistedMellin.mem_exceptionalZeros
        (1 : DirichletCharacter ℂ 1) T w).mp hw).2.2
      rw [← hgap]
      exact sub_pos.mpr (regularized_zero_data _ hwZero).1
  refine ⟨δ, hδpos, hδle.trans (by norm_num), ?_⟩
  intro z hzT hzRe hz
  have hzMem : z ∈ zeros :=
    (GoldbachTwistedMellin.mem_exceptionalZeros (1 : DirichletCharacter ℂ 1) T z).mpr
      ⟨by linarith only [hδle, hzRe], hzT, hz⟩
  have hzGap : 1 - z.re ∈ gaps :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨z, hzMem, rfl⟩)
  have hmin : δ ≤ 1 - z.re := Finset.min'_le gaps _ hzGap
  linarith only [hmin, hzRe]

/- Siegel's line bound and a uniform derivative bound give a lower bound
for the distance of a bounded-height zero to the line `re = 1`. -/
set_option maxHeartbeats 2500000 in
private theorem bounded_nonprincipal_zero_gap {ε T : ℝ}
    (hε : 0 < ε) (hε₂ : ε ≤ 1 / 2) (hT : 0 ≤ T) :
    ∃ c D : ℝ, 0 < c ∧ 0 < D ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ≠ 1 →
        ∀ z : ℂ, |z.im| ≤ T → 1 - ε / 2 ≤ z.re → z.re < 1 → χ.LFunction z = 0 →
          c ≤ D * (1 - z.re) * (((q : ℝ) + 2) * (T + 4))^(3 * ε) := by
  obtain ⟨c, hc, hLine⟩ := OAI.LargePrimeGaps.nonprincipal_line_lower hε (by linarith)
  obtain ⟨D, hD, hDeriv⟩ := OAI.LargePrimeGaps.LFunction_deriv_norm_small_power hε hε₂
  refine ⟨c, D, hc, hD, ?_⟩
  intro q _ χ hPrim hχ z hzT hzLeft hzRight hz
  let w : ℂ := 1 + I * (z.im : ℂ)
  let W : ℝ := ((q : ℝ) + 2) * (T + 4)
  have hW : 0 < W := by dsimp [W]; positivity
  have hRe : w.re = 1 := by simp [w, Complex.mul_re]
  have hwNorm : ‖w‖ ≤ 1 + |z.im| := by
    simpa only [w, norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs] using (norm_add_le (1 : ℂ) (I * (z.im : ℂ)))
  have hDist : ‖w - z‖ = 1 - z.re := by
    have he : w - z = ((1 - z.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [w, Complex.mul_re, Complex.mul_im]
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hzRight.le)]
  have hzBall : z ∈ Metric.closedBall w (ε / 2) := by
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, hDist]
    linarith only [hzLeft]
  have hwBall : w ∈ Metric.closedBall w (ε / 2) :=
    Metric.mem_closedBall_self (by positivity)
  have hDerivBall (s : ℂ) (hs : s ∈ Metric.closedBall w (ε / 2)) :
      ‖deriv χ.LFunction s‖ ≤ D * W^(2 * ε) := by
    have hsDist : ‖s - w‖ ≤ ε / 2 := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hs
    have hsRe : 1 - ε / 2 ≤ s.re := by
      have hh := (neg_le_abs (s - w).re).trans (Complex.abs_re_le_norm (s - w))
      rw [Complex.sub_re, hRe] at hh
      linarith only [hsDist, hh]
    have hsNorm : ‖s‖ + 2 ≤ T + 4 := by
      have hh : ‖s‖ ≤ ‖s - w‖ + ‖w‖ := by
        simpa only [sub_add_cancel] using norm_add_le (s - w) w
      linarith only [hh, hsDist, hwNorm, hzT, hε₂]
    apply (hDeriv q χ hχ s hsRe).trans
    apply mul_le_mul_of_nonneg_left _ hD.le
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    exact mul_le_mul_of_nonneg_left hsNorm (by positivity)
  have hUpper : ‖χ.LFunction w‖ ≤ D * W^(2 * ε) * (1 - z.re) := by
    have hh := Convex.norm_image_sub_le_of_norm_deriv_le (f := χ.LFunction)
      (fun s _ => differentiable_LFunction hχ s) hDerivBall
      (convex_closedBall w (ε / 2)) hzBall hwBall
    simpa only [hz, sub_zero, hDist] using hh
  have hBase : ((q : ℝ) + 2) * (|z.im| + 2) ≤ W :=
    mul_le_mul_of_nonneg_left (by linarith only [hzT]) (by positivity)
  have hLower : c * W^(-ε) ≤ ‖χ.LFunction w‖ := by
    apply le_trans _ (hLine q χ hPrim hχ z.im)
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) hBase (neg_nonpos.mpr hε.le)) hc.le
  calc
    c = (c * W^(-ε)) * W^ε := by
      rw [mul_assoc, ← Real.rpow_add hW, neg_add_cancel, Real.rpow_zero, mul_one]
    _ ≤ (D * W^(2 * ε) * (1 - z.re)) * W^ε :=
      mul_le_mul_of_nonneg_right (hLower.trans hUpper) (Real.rpow_nonneg hW.le _)
    _ = D * (1 - z.re) * (W^(2 * ε) * W^ε) := by ring
    _ = _ := by rw [← Real.rpow_add hW, show 2 * ε + ε = 3 * ε by ring]

set_option maxHeartbeats 2500000 in
private theorem shortHeight_le_sq {n q : ℕ} [NeZero q] (hn : 32 ≤ n) :
    PacketCorrectionPartition.shortHeight n (PacketCanonicalDiscrepancy.cutoff n) q ≤
      (n : ℝ)^2 := by
  have hnR : (32 : ℝ) ≤ n := by exact_mod_cast hn
  have hnPos : (0 : ℝ) < n := by linarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hCut : (PacketCanonicalDiscrepancy.cutoff n : ℝ) ≤ (n : ℝ)^(2/5 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hnPos.le _)
  unfold PacketCorrectionPartition.shortHeight
  calc
    _ ≤ 32 * (n : ℝ)^(1/100 : ℝ) * (PacketCanonicalDiscrepancy.cutoff n : ℝ) :=
      div_le_self (by positivity) hq
    _ ≤ 32 * (n : ℝ)^(1/100 : ℝ) * (n : ℝ)^(2/5 : ℝ) :=
      mul_le_mul_of_nonneg_left hCut (by positivity)
    _ = 32 * (n : ℝ)^(1/100 + 2/5 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hnPos]
    _ ≤ 32 * (n : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (by linarith : (1 : ℝ) ≤ n) (by norm_num : (1/100 + 2/5 : ℝ) ≤ 1)
    _ ≤ (n : ℝ)^2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right hnR hnPos.le

set_option maxHeartbeats 2500000 in
private theorem realGap_eq_vK (n : ℕ) :
    PacketCorrectionPartition.realGap n = V1l.V2j 986 (n : ℝ) := by
  norm_num [PacketCorrectionPartition.realGap, V1l.V2j]

set_option maxHeartbeats 2500000 in
private theorem log_natCast_tendsto :
    Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))

set_option maxHeartbeats 2500000 in
private theorem realGap_tendsto :
    Tendsto PacketCorrectionPartition.realGap atTop (𝓝 0) := by
  have ht := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    log_natCast_tendsto).const_mul (3000 : ℝ)
  simp only [mul_zero] at ht
  convert ht using 1
  ext n
  simp only [Function.comp_def, id_eq, PacketCorrectionPartition.realGap, mul_div_assoc]

set_option maxHeartbeats 2500000 in
private theorem realGap_mul_sqrt_lt_eventually {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, PacketCorrectionPartition.realGap n *
      (Real.log (n : ℝ))^(1/2 : ℝ) < a := by
  have hR := (isLittleO_log_rpow_atTop
    (by norm_num : (0 : ℝ) < 1/2)).tendsto_div_nhds_zero
  have ht := (hR.comp log_natCast_tendsto).const_mul (3000 : ℝ)
  simp only [mul_zero] at ht
  have hSmall : ∀ᶠ n : ℕ in atTop, 3000 *
      (Real.log (Real.log (n : ℝ)) / (Real.log (n : ℝ))^(1/2 : ℝ)) < a := by
    have hh := ht.eventually (gt_mem_nhds ha)
    simpa only [Function.comp_def, Set.mem_Iio] using hh
  filter_upwards [hSmall, log_natCast_tendsto.eventually_ge_atTop (1 : ℝ)] with n hS hL
  let L := Real.log (n : ℝ)
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hLp : 0 < L^(1/2 : ℝ) := Real.rpow_pos_of_pos hLpos _
  have hp : (L^(1/2 : ℝ))^2 = L := by
    rw [← Real.rpow_mul_natCast hLpos.le]
    norm_num
  calc
    _ = (3000 * Real.log L / (L^(1/2 : ℝ))^2) * L^(1/2 : ℝ) := by
      rw [hp]
      rfl
    _ = 3000 * (Real.log L / L^(1/2 : ℝ)) := by
      field_simp
    _ < a := hS

/- Primitive conductors of polylogarithmic size have no regularized
zeros in the near window used by the correction partition. -/
set_option maxHeartbeats 2500000 in
theorem eventually_polylog_no_near_zero (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (Real.log (n : ℝ))^M →
      ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ z : ℂ,
        PacketCorrectionPartition.near n (PacketCanonicalDiscrepancy.cutoff n) q z →
        Goldbach.regularizedL χ z ≠ 0 := by
  obtain ⟨T, hT, X₀, hHigh⟩ := actual_high_zero_gap_polylog 986 M
  obtain ⟨δ, hδ, _, hPrincipal⟩ := bounded_principal_zero_free T
  let ε : ℝ := 1 / (6 * ((M : ℝ) + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε₂ : ε ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 6 * ((M : ℝ) + 1))).2
    nlinarith only [Nat.cast_nonneg (α := ℝ) M]
  obtain ⟨c, D, hc, hD, hLow⟩ := bounded_nonprincipal_zero_gap hε hε₂ hT.le
  let C : ℝ := 3 * (T + 4)
  have hC : 0 < C := by dsimp [C]; positivity
  have hScale : 0 < D * C^(3 * ε) := by positivity
  have hExponent : (M : ℝ) * (3 * ε) ≤ (1/2 : ℝ) := by
    calc
      _ = ((M : ℝ) * 3) / (6 * ((M : ℝ) + 1)) := by dsimp [ε]; ring
      _ ≤ _ := (div_le_iff₀ (by positivity)).2 (by nlinarith only [Nat.cast_nonneg (α := ℝ) M])
  have hEventuallyX := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop X₀
  have hEventuallyL := log_natCast_tendsto.eventually_ge_atTop (1 : ℝ)
  have hEventuallyδ := realGap_tendsto.eventually (gt_mem_nhds hδ)
  have hEventuallyε := realGap_tendsto.eventually (gt_mem_nhds (by positivity : 0 < ε / 2))
  have hEventuallyScale := realGap_mul_sqrt_lt_eventually (div_pos hc hScale)
  filter_upwards [eventually_ge_atTop (32 : ℕ), hEventuallyX, hEventuallyL,
    hEventuallyδ, hEventuallyε, hEventuallyScale]
    with n hn hX hL hGapδ hGapε hGapScale
  intro q _ hq χ hPrim z hNear hz
  obtain ⟨hzre, hzL⟩ := regularized_zero_data χ hz
  have hNearRe := hNear.2
  by_cases hzT : T ≤ |z.im|
  · have hUpper : |z.im| ≤ (n : ℝ)^2 := hNear.1.le.trans (shortHeight_le_sq hn)
    have hContr := hHigh (n : ℝ) hX q hq χ z hzT hUpper hzre hzL
    rw [← realGap_eq_vK n] at hContr
    exact (not_le_of_gt hNearRe) hContr
  have hzT' : |z.im| ≤ T := (lt_of_not_ge hzT).le
  by_cases hχ : χ = 1
  · subst χ
    have hqOne : q = 1 :=
      ((DirichletCharacter.isPrimitive_def _).mp hPrim).symm.trans
        DirichletCharacter.conductor_one
    subst q
    change PacketCorrectionPartition.realGap n < δ at hGapδ
    exact hPrincipal z hzT' (by linarith only [hNearRe, hGapδ]) hz
  let L := Real.log (n : ℝ)
  let W : ℝ := ((q : ℝ) + 2) * (T + 4)
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hNearGap : 1 - z.re ≤ PacketCorrectionPartition.realGap n := by
    linarith only [hNearRe]
  have hGapNonneg : 0 ≤ PacketCorrectionPartition.realGap n :=
    (sub_nonneg.mpr hzre.le).trans hNearGap
  have hzLeft : 1 - ε / 2 ≤ z.re := by
    change PacketCorrectionPartition.realGap n < ε / 2 at hGapε
    linarith only [hNearGap, hGapε]
  have hBase : W ≤ C * L^M := by
    have hh : (q : ℝ) + 2 ≤ 3 * L^M := by
      have hp : 1 ≤ L^M := one_le_pow₀ hL
      linarith only [hq, hp]
    calc
      W ≤ (3 * L^M) * (T + 4) := mul_le_mul_of_nonneg_right hh (by positivity)
      _ = C * L^M := by dsimp [C]; ring
  have hPow : W^(3 * ε) ≤ C^(3 * ε) * L^(1/2 : ℝ) := calc
    _ ≤ (C * L^M)^(3 * ε) := Real.rpow_le_rpow hW hBase (by positivity)
    _ = C^(3 * ε) * L^((M : ℝ) * (3 * ε)) := by
      rw [Real.mul_rpow hC.le (pow_nonneg hLpos.le _), Real.rpow_natCast_mul hLpos.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL hExponent) (Real.rpow_nonneg hC.le _)
  have hLower := hLow q χ hPrim hχ z hzT' hzLeft hzre hzL
  have hContr : c < c := calc
    c ≤ D * (1 - z.re) * W^(3 * ε) := hLower
    _ ≤ D * PacketCorrectionPartition.realGap n * (C^(3 * ε) * L^(1/2 : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hNearGap hD.le) hPow
        (Real.rpow_nonneg hW _) (mul_nonneg hD.le hGapNonneg)
    _ = (PacketCorrectionPartition.realGap n * L^(1/2 : ℝ)) * (D * C^(3 * ε)) := by ring
    _ < c := (lt_div_iff₀ hScale).mp hGapScale
  exact (lt_irrefl c) hContr

set_option maxHeartbeats 2500000 in
private theorem quadratic_level_le_eight_oddPart {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hPrim : χ.IsPrimitive) (hχ : χ^2 = 1) :
    q ≤ 8 * PacketResidualPrincipal.poleOddPart q := by
  let k := q.factorization 2
  let d := PacketResidualPrincipal.poleOddPart q
  have hd : 0 < d := Nat.ordCompl_pos 2 (NeZero.ne q)
  have hq : 2^k * d = q := Nat.ordProj_mul_ordCompl_eq_self q 2
  have hTransport (m : ℕ) (hm : m = q) :
      ∃ ψ : DirichletCharacter ℂ m, ψ.IsPrimitive ∧ ψ.IsQuadratic := by
    subst m
    exact ⟨χ, hPrim, MulChar.isQuadratic_iff_sq_eq_one.mpr hχ⟩
  obtain ⟨ψ, hψp, hψq⟩ := hTransport _ hq
  calc
    q = 2^k * d := hq.symm
    _ ≤ 8 * d := Binary13.dD.au4 k d hd ψ hψp hψq

/- The principal and quadratic cases of the exact near-zero obstruction
for denominators with small odd part. -/
set_option maxHeartbeats 2500000 in
theorem eventually_principal_or_quadratic_no_near_zero (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (q : ℕ) [NeZero q],
      q ≤ PacketCanonicalDiscrepancy.cutoff n →
      PacketResidualPrincipal.poleOddPart q ≤ PacketResidualPrincipal.poleLog n^B →
      ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive → (χ = 1 ∨ χ^2 = 1) →
      ∀ z : ℂ, PacketCorrectionPartition.near n (PacketCanonicalDiscrepancy.cutoff n) q z →
        Goldbach.regularizedL χ z ≠ 0 := by
  let C : ℝ := 16 / Real.log 2
  have hEventually := log_natCast_tendsto.eventually_ge_atTop (8 * C^B)
  filter_upwards [eventually_ge_atTop (2 : ℕ), hEventually,
    eventually_polylog_no_near_zero (B + 1)] with n hn hBound hFree
  intro q _ _ hOdd χ hPrim hChar z hNear
  have hχ : χ^2 = 1 := hChar.elim (fun h => by simp [h]) id
  have hLevel := quadratic_level_le_eight_oddPart χ hPrim hχ
  let L := Real.log (n : ℝ)
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hPoleHeight : (PacketResidualPrincipal.poleLog n : ℝ) ≤ (PacketSmallRadical.smallOddHeight n : ℝ) := by
    unfold PacketResidualPrincipal.poleLog PacketSmallRadical.smallOddHeight
    exact_mod_cast (show Nat.log 2 (n + 2) ≤ 8 * Nat.log 2 (n + 2) by omega)
  have hPole : (PacketResidualPrincipal.poleLog n : ℝ) ≤ C * L :=
    hPoleHeight.trans (PacketSmallRadical.smallOddHeight_log_bounds hn).2
  have hOdd' : (PacketResidualPrincipal.poleOddPart q : ℝ) ≤ (PacketResidualPrincipal.poleLog n : ℝ)^B := by
    exact_mod_cast hOdd
  have hq : (q : ℝ) ≤ L^(B + 1) := calc
    _ ≤ 8 * (PacketResidualPrincipal.poleOddPart q : ℝ) := by exact_mod_cast hLevel
    _ ≤ 8 * (PacketResidualPrincipal.poleLog n : ℝ)^B :=
      mul_le_mul_of_nonneg_left hOdd' (by norm_num)
    _ ≤ 8 * (C * L)^B :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hPole _) (by norm_num)
    _ = (8 * C^B) * L^B := by rw [mul_pow]; ring
    _ ≤ _ := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right hBound (pow_nonneg hL _)
  exact hFree q hq χ hPrim z hNear

end PacketSmallOddPrincipalQuadratic

end

/-!
The nonquadratic case uses the Postnikov expansion and the Korobov double
sum in Banks and Shparlinski, arXiv:1605.07553, Sections 4 and 5.
-/
namespace PacketSmallOddResidual

open Filter

set_option maxHeartbeats 2500000 in
theorem eventually_noSmallNearZeros (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, noSmallNearZeros n B := by
  obtain ⟨C, hC, hGrowth⟩ := eventually_primitive_growth B
  apply eventually_noSmallNearZeros_of_character_cases B 7 hC hGrowth
  filter_upwards [PacketSmallOddPrincipalQuadratic.eventually_principal_or_quadratic_no_near_zero B]
    with n hReal
  intro q _ hq hOdd χ hPrim hSq z hz
  exact hReal q hq hOdd χ hPrim (Or.inr hSq) z hz

end PacketSmallOddResidual

end WideSmallProvider

end

section

open Filter
open scoped Topology

namespace PacketFixedWindowSmallOdd

noncomputable section

set_option maxHeartbeats 2500000 in
def liftedTarget (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (29 / 10 : ℝ)⌋₊

set_option maxHeartbeats 2500000 in
def denominatorCap (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (3 / 20 : ℝ)⌋₊

set_option maxHeartbeats 2500000 in
def realGap (n : ℕ) : ℝ :=
  1000 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)

set_option maxHeartbeats 2500000 in
theorem eventually_compare :
    ∀ᶠ n : ℕ in atTop,
      let m := liftedTarget n
      n ≤ m ∧ denominatorCap n ≤ ⌊(m : ℝ) ^ (2 / 5 : ℝ)⌋₊ ∧
        realGap n ≤ 3000 * Real.log (Real.log (m : ℝ)) / Real.log (m : ℝ) ∧
        ∀ r : ℕ, 1 ≤ r → r ≤ denominatorCap n →
          4 * (n : ℝ) ≤
            32 * (m : ℝ) ^ (1 / 100 : ℝ) * ((⌊(m : ℝ) ^ (2 / 5 : ℝ)⌋₊ : ℕ) : ℝ) / (r : ℝ) := by
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hPower := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/10000)).comp hNat
  have hLog := Real.tendsto_log_atTop.comp hNat
  filter_upwards [eventually_ge_atTop (1 : ℕ), hPower.eventually_ge_atTop 2,
    hLog.eventually_ge_atTop 1] with n hn hPowerN hLogN
  change (2 : ℝ) ≤ (n : ℝ) ^ (1 / 10000 : ℝ) at hPowerN
  change (1 : ℝ) ≤ Real.log (n : ℝ) at hLogN
  let m := liftedTarget n
  have hnOne : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hnPos : 0 < (n : ℝ) := zero_lt_one.trans_le hnOne
  have hm : n ≤ m := by
    unfold m liftedTarget
    apply Nat.le_floor
    calc
      (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ (29 / 10 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hnOne (by norm_num)
  have hnm : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmPos : 0 < (m : ℝ) := hnPos.trans_le hnm
  have hmUpper : (m : ℝ) ≤ (n : ℝ) ^ (29 / 10 : ℝ) := Nat.floor_le (by positivity)
  have hLargePower : (2 : ℝ) ≤ (n : ℝ) ^ (29 / 10 : ℝ) :=
    hPowerN.trans (Real.rpow_le_rpow_of_exponent_le hnOne (by norm_num))
  have hmLower : (n : ℝ) ^ (2899 / 1000 : ℝ) ≤ (m : ℝ) := by
    calc
      _ ≤ (n : ℝ) ^ (2899 / 1000 : ℝ) * ((n : ℝ) ^ (1 / 1000 : ℝ) / 2) :=
        le_mul_of_one_le_right (by positivity) (by
          have h := hPowerN.trans (Real.rpow_le_rpow_of_exponent_le hnOne
            (by norm_num : (1 / 10000 : ℝ) ≤ 1 / 1000))
          linarith only [h])
      _ = (n : ℝ) ^ (29 / 10 : ℝ) / 2 := by
        rw [← mul_div_assoc, ← Real.rpow_add hnPos]
        norm_num
      _ ≤ _ := by
        have hf := Nat.lt_floor_add_one ((n : ℝ) ^ (29 / 10 : ℝ))
        change (n : ℝ) ^ (29 / 10 : ℝ) < (m : ℝ) + 1 at hf
        linarith only [hLargePower, hf]
  have hLift (p : ℝ) (hp : 0 ≤ p) : (n : ℝ) ^ (2899 / 1000 * p) ≤ (m : ℝ) ^ p := by
    rw [Real.rpow_mul hnPos.le]
    exact Real.rpow_le_rpow (by positivity) hmLower hp
  have hCap : denominatorCap n ≤ ⌊(m : ℝ) ^ (2 / 5 : ℝ)⌋₊ := by
    unfold denominatorCap
    apply Nat.floor_le_floor
    exact (Real.rpow_le_rpow_of_exponent_le hnOne
      (by norm_num : (3/20 : ℝ) ≤ 2899/1000 * (2/5))).trans (hLift _ (by norm_num))
  have hLogMono : Real.log (n : ℝ) ≤ Real.log (m : ℝ) := Real.log_le_log hnPos hnm
  have hLogUpper : Real.log (m : ℝ) ≤ (29 / 10 : ℝ) * Real.log (n : ℝ) := by
    have h := Real.log_le_log hmPos hmUpper
    rw [Real.log_rpow hnPos] at h
    exact h
  have hLogNPos : 0 < Real.log (n : ℝ) := zero_lt_one.trans_le hLogN
  have hLogMPos : 0 < Real.log (m : ℝ) := hLogNPos.trans_le hLogMono
  have hLogLog : Real.log (Real.log (n : ℝ)) ≤ Real.log (Real.log (m : ℝ)) :=
    Real.log_le_log hLogNPos hLogMono
  have hLogLogNonneg : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg hLogN
  have hGap : realGap n ≤ 3000 * Real.log (Real.log (m : ℝ)) / Real.log (m : ℝ) := by
    unfold realGap
    apply (div_le_div_iff₀ hLogNPos hLogMPos).mpr
    calc
      _ ≤ (1000 * Real.log (Real.log (n : ℝ))) * ((29 / 10 : ℝ) * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hLogUpper (by positivity)
      _ ≤ (3000 * Real.log (Real.log (n : ℝ))) * Real.log (n : ℝ) := by
        nlinarith only [mul_nonneg hLogLogNonneg hLogNPos.le]
      _ ≤ _ := by gcongr
  have hmPow : (2 : ℝ) ≤ (m : ℝ) ^ (2 / 5 : ℝ) := hPowerN.trans
    ((Real.rpow_le_rpow_of_exponent_le hnOne
      (by norm_num : (1/10000 : ℝ) ≤ 2899/1000 * (2/5))).trans (hLift _ (by norm_num)))
  have hmFloor : (m : ℝ) ^ (2 / 5 : ℝ) / 2 ≤ ((⌊(m : ℝ) ^ (2 / 5 : ℝ)⌋₊ : ℕ) : ℝ) := by
    have h := Nat.lt_floor_add_one ((m : ℝ) ^ (2 / 5 : ℝ))
    linarith only [hmPow, h]
  refine ⟨hm, hCap, hGap, ?_⟩
  intro r hr hrCap
  have hr₀ : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r from hr)
  have hrBound : (r : ℝ) ≤ (n : ℝ) ^ (3 / 20 : ℝ) :=
    (show (r : ℝ) ≤ (denominatorCap n : ℝ) by exact_mod_cast hrCap).trans
      (Nat.floor_le (by positivity))
  have hmHeight : (n : ℝ) ^ (23 / 20 : ℝ) ≤ (m : ℝ) ^ (41 / 100 : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hnOne
      (by norm_num : (23 / 20 : ℝ) ≤ 2899 / 1000 * (41 / 100))).trans (hLift _ (by norm_num))
  apply (le_div_iff₀ hr₀).2
  calc
    4 * (n : ℝ) * (r : ℝ) ≤ 4 * (n : ℝ) * (n : ℝ) ^ (3 / 20 : ℝ) :=
      mul_le_mul_of_nonneg_left hrBound (by positivity)
    _ = 4 * (n : ℝ) ^ (23 / 20 : ℝ) := by
      rw [show 4 * (n : ℝ) * (n : ℝ) ^ (3 / 20 : ℝ) =
          4 * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (3 / 20 : ℝ)) by simp only [Real.rpow_one, mul_assoc],
        ← Real.rpow_add hnPos]
      norm_num
    _ ≤ 4 * (m : ℝ) ^ (41 / 100 : ℝ) := mul_le_mul_of_nonneg_left hmHeight (by norm_num)
    _ ≤ 16 * (m : ℝ) ^ (41 / 100 : ℝ) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = 32 * (m : ℝ) ^ (1 / 100 : ℝ) * ((m : ℝ) ^ (2 / 5 : ℝ) / 2) := by
      rw [show 32 * (m : ℝ) ^ (1 / 100 : ℝ) * ((m : ℝ) ^ (2 / 5 : ℝ) / 2) =
        16 * ((m : ℝ) ^ (1 / 100 : ℝ) * (m : ℝ) ^ (2 / 5 : ℝ)) by ring,
        ← Real.rpow_add hmPos]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hmFloor (by positivity)

end

end PacketFixedWindowSmallOdd

end

section

open Filter
open Goldbach (regularizedL)
open scoped Topology

namespace PacketFixedWindowSmallOdd

set_option maxHeartbeats 2500000 in
theorem eventually_noSmallNearZeros (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (r : ℕ) [NeZero r], r ≤ denominatorCap n →
      r / 2 ^ (r.factorization 2) ≤ (Nat.log 2 (n + 2)) ^ B →
      ∀ (χ : DirichletCharacter ℂ r), χ.IsPrimitive →
      ∀ z : ℂ, |z.im| ≤ 2 * (n : ℝ) → 1 - realGap n < z.re →
        regularizedL χ z ≠ 0 := by
  have hCompare := eventually_compare
  have hT : Tendsto liftedTarget atTop atTop :=
    tendsto_atTop_mono' atTop (hCompare.mono fun _ hn => hn.1) tendsto_id
  have hOld := hT.eventually (WideSmallProvider.PacketSmallOddResidual.eventually_noSmallNearZeros B)
  filter_upwards [hCompare, hOld, eventually_ge_atTop (1 : ℕ)] with n hn hZero hn₁
  intro r inst hr hOdd χ hPrim z hIm hRe
  have hr₁ : 1 ≤ r := NeZero.pos r
  have hOddLift : r / 2 ^ (r.factorization 2) ≤ (Nat.log 2 (liftedTarget n + 2)) ^ B :=
    hOdd.trans (Nat.pow_le_pow_left (Nat.log_mono_right (Nat.add_le_add_right hn.1 2)) _)
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn₁
  have hIm' : |z.im| < 4 * (n : ℝ) := hIm.trans_lt (by linarith)
  exact hZero r (hr.trans hn.2.1) hOddLift χ hPrim z
    ⟨hIm'.trans_le (hn.2.2.2 r hr₁ hr), by
      have hGap := hn.2.2.1
      change 1 - (3000 * Real.log (Real.log (liftedTarget n : ℝ)) /
        Real.log (liftedTarget n : ℝ)) < z.re
      linarith only [hRe, hGap]⟩

end PacketFixedWindowSmallOdd

end
end

section
-- The denominator lift and the near-zero exclusion use the audited small-odd provider
-- WideSmallProvider.PacketSmallOddResidual.eventually_noSmallNearZeros.

section

open Filter
open scoped Topology

namespace PacketLargeSieveSmallOdd

noncomputable section

set_option maxHeartbeats 2500000 in
def liftedTarget (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (16 / 5 : ℝ)⌋₊

set_option maxHeartbeats 2500000 in
def denominatorCap (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (3 / 10 : ℝ)⌋₊

set_option maxHeartbeats 2500000 in
def realGap (n : ℕ) : ℝ :=
  930 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)

set_option maxHeartbeats 2500000 in
theorem eventually_compare :
    ∀ᶠ n : ℕ in atTop,
      let m := liftedTarget n
      n ≤ m ∧ denominatorCap n ≤ ⌊(m : ℝ) ^ (2 / 5 : ℝ)⌋₊ ∧
        realGap n ≤ 3000 * Real.log (Real.log (m : ℝ)) / Real.log (m : ℝ) ∧
        ∀ r : ℕ, 1 ≤ r → r ≤ denominatorCap n →
          4 * (n : ℝ) ≤
            32 * (m : ℝ) ^ (1 / 100 : ℝ) * ((⌊(m : ℝ) ^ (2 / 5 : ℝ)⌋₊ : ℕ) : ℝ) / (r : ℝ) := by
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hPower := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/10000)).comp hNat
  have hLog := Real.tendsto_log_atTop.comp hNat
  filter_upwards [eventually_ge_atTop (1 : ℕ), hPower.eventually_ge_atTop 2,
    hLog.eventually_ge_atTop 1] with n hn hPowerN hLogN
  change (2 : ℝ) ≤ (n : ℝ) ^ (1 / 10000 : ℝ) at hPowerN
  change (1 : ℝ) ≤ Real.log (n : ℝ) at hLogN
  let m := liftedTarget n
  have hnOne : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hnPos : 0 < (n : ℝ) := zero_lt_one.trans_le hnOne
  have hm : n ≤ m := by
    unfold m liftedTarget
    apply Nat.le_floor
    calc
      (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ (16 / 5 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hnOne (by norm_num)
  have hnm : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmPos : 0 < (m : ℝ) := hnPos.trans_le hnm
  have hmUpper : (m : ℝ) ≤ (n : ℝ) ^ (16 / 5 : ℝ) := Nat.floor_le (by positivity)
  have hLargePower : (2 : ℝ) ≤ (n : ℝ) ^ (16 / 5 : ℝ) :=
    hPowerN.trans (Real.rpow_le_rpow_of_exponent_le hnOne (by norm_num))
  have hmLower : (n : ℝ) ^ (3199 / 1000 : ℝ) ≤ (m : ℝ) := by
    calc
      _ ≤ (n : ℝ) ^ (3199 / 1000 : ℝ) * ((n : ℝ) ^ (1 / 1000 : ℝ) / 2) :=
        le_mul_of_one_le_right (by positivity) (by
          have h := hPowerN.trans (Real.rpow_le_rpow_of_exponent_le hnOne
            (by norm_num : (1 / 10000 : ℝ) ≤ 1 / 1000))
          linarith only [h])
      _ = (n : ℝ) ^ (16 / 5 : ℝ) / 2 := by
        rw [← mul_div_assoc, ← Real.rpow_add hnPos]
        norm_num
      _ ≤ _ := by
        have hf := Nat.lt_floor_add_one ((n : ℝ) ^ (16 / 5 : ℝ))
        change (n : ℝ) ^ (16 / 5 : ℝ) < (m : ℝ) + 1 at hf
        linarith only [hLargePower, hf]
  have hLift (p : ℝ) (hp : 0 ≤ p) : (n : ℝ) ^ (3199 / 1000 * p) ≤ (m : ℝ) ^ p := by
    rw [Real.rpow_mul hnPos.le]
    exact Real.rpow_le_rpow (by positivity) hmLower hp
  have hCap : denominatorCap n ≤ ⌊(m : ℝ) ^ (2 / 5 : ℝ)⌋₊ := by
    unfold denominatorCap
    apply Nat.floor_le_floor
    exact (Real.rpow_le_rpow_of_exponent_le hnOne
      (by norm_num : (3/10 : ℝ) ≤ 3199/1000 * (2/5))).trans (hLift _ (by norm_num))
  have hLogMono : Real.log (n : ℝ) ≤ Real.log (m : ℝ) := Real.log_le_log hnPos hnm
  have hLogUpper : Real.log (m : ℝ) ≤ (16 / 5 : ℝ) * Real.log (n : ℝ) := by
    have h := Real.log_le_log hmPos hmUpper
    rw [Real.log_rpow hnPos] at h
    exact h
  have hLogNPos : 0 < Real.log (n : ℝ) := zero_lt_one.trans_le hLogN
  have hLogMPos : 0 < Real.log (m : ℝ) := hLogNPos.trans_le hLogMono
  have hLogLog : Real.log (Real.log (n : ℝ)) ≤ Real.log (Real.log (m : ℝ)) :=
    Real.log_le_log hLogNPos hLogMono
  have hLogLogNonneg : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg hLogN
  have hGap : realGap n ≤ 3000 * Real.log (Real.log (m : ℝ)) / Real.log (m : ℝ) := by
    unfold realGap
    apply (div_le_div_iff₀ hLogNPos hLogMPos).mpr
    calc
      _ ≤ (930 * Real.log (Real.log (n : ℝ))) * ((16 / 5 : ℝ) * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hLogUpper (by positivity)
      _ ≤ (3000 * Real.log (Real.log (n : ℝ))) * Real.log (n : ℝ) := by
        nlinarith only [mul_nonneg hLogLogNonneg hLogNPos.le]
      _ ≤ _ := by gcongr
  have hmPow : (2 : ℝ) ≤ (m : ℝ) ^ (2 / 5 : ℝ) := hPowerN.trans
    ((Real.rpow_le_rpow_of_exponent_le hnOne
      (by norm_num : (1/10000 : ℝ) ≤ 3199/1000 * (2/5))).trans (hLift _ (by norm_num)))
  have hmFloor : (m : ℝ) ^ (2 / 5 : ℝ) / 2 ≤ ((⌊(m : ℝ) ^ (2 / 5 : ℝ)⌋₊ : ℕ) : ℝ) := by
    have h := Nat.lt_floor_add_one ((m : ℝ) ^ (2 / 5 : ℝ))
    linarith only [hmPow, h]
  refine ⟨hm, hCap, hGap, ?_⟩
  intro r hr hrCap
  have hr₀ : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r from hr)
  have hrBound : (r : ℝ) ≤ (n : ℝ) ^ (3 / 10 : ℝ) :=
    (show (r : ℝ) ≤ (denominatorCap n : ℝ) by exact_mod_cast hrCap).trans
      (Nat.floor_le (by positivity))
  have hmHeight : (n : ℝ) ^ (13 / 10 : ℝ) ≤ (m : ℝ) ^ (41 / 100 : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hnOne
      (by norm_num : (13 / 10 : ℝ) ≤ 3199 / 1000 * (41 / 100))).trans (hLift _ (by norm_num))
  apply (le_div_iff₀ hr₀).2
  calc
    4 * (n : ℝ) * (r : ℝ) ≤ 4 * (n : ℝ) * (n : ℝ) ^ (3 / 10 : ℝ) :=
      mul_le_mul_of_nonneg_left hrBound (by positivity)
    _ = 4 * (n : ℝ) ^ (13 / 10 : ℝ) := by
      rw [show 4 * (n : ℝ) * (n : ℝ) ^ (3 / 10 : ℝ) =
          4 * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (3 / 10 : ℝ)) by simp only [Real.rpow_one, mul_assoc],
        ← Real.rpow_add hnPos]
      norm_num
    _ ≤ 4 * (m : ℝ) ^ (41 / 100 : ℝ) := mul_le_mul_of_nonneg_left hmHeight (by norm_num)
    _ ≤ 16 * (m : ℝ) ^ (41 / 100 : ℝ) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = 32 * (m : ℝ) ^ (1 / 100 : ℝ) * ((m : ℝ) ^ (2 / 5 : ℝ) / 2) := by
      rw [show 32 * (m : ℝ) ^ (1 / 100 : ℝ) * ((m : ℝ) ^ (2 / 5 : ℝ) / 2) =
        16 * ((m : ℝ) ^ (1 / 100 : ℝ) * (m : ℝ) ^ (2 / 5 : ℝ)) by ring,
        ← Real.rpow_add hmPos]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hmFloor (by positivity)

end

end PacketLargeSieveSmallOdd

end

section

open Filter
open Goldbach (regularizedL)
open scoped Topology

namespace PacketLargeSieveSmallOdd

set_option maxHeartbeats 2500000 in
theorem eventually_noSmallNearZeros (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (r : ℕ) [NeZero r], r ≤ denominatorCap n →
      r / 2 ^ (r.factorization 2) ≤ (Nat.log 2 (n + 2)) ^ B →
      ∀ (χ : DirichletCharacter ℂ r), χ.IsPrimitive →
      ∀ z : ℂ, |z.im| ≤ 2 * (n : ℝ) → 1 - realGap n < z.re →
        regularizedL χ z ≠ 0 := by
  have hCompare := eventually_compare
  have hT : Tendsto liftedTarget atTop atTop :=
    tendsto_atTop_mono' atTop (hCompare.mono fun _ hn => hn.1) tendsto_id
  have hOld := hT.eventually (WideSmallProvider.PacketSmallOddResidual.eventually_noSmallNearZeros B)
  filter_upwards [hCompare, hOld, eventually_ge_atTop (1 : ℕ)] with n hn hZero hn₁
  intro r inst hr hOdd χ hPrim z hIm hRe
  have hr₁ : 1 ≤ r := NeZero.pos r
  have hOddLift : r / 2 ^ (r.factorization 2) ≤ (Nat.log 2 (liftedTarget n + 2)) ^ B :=
    hOdd.trans (Nat.pow_le_pow_left (Nat.log_mono_right (Nat.add_le_add_right hn.1 2)) _)
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn₁
  have hIm' : |z.im| < 4 * (n : ℝ) := hIm.trans_lt (by linarith)
  exact hZero r (hr.trans hn.2.1) hOddLift χ hPrim z
    ⟨hIm'.trans_le (hn.2.2.2 r hr₁ hr), by
      have hGap := hn.2.2.1
      change 1 - (3000 * Real.log (Real.log (liftedTarget n : ℝ)) /
        Real.log (liftedTarget n : ℝ)) < z.re
      linarith only [hRe, hGap]⟩

end PacketLargeSieveSmallOdd

end
end

section
namespace PacketWideFarMoment

open Finset

-- The three tail lemmas below use the proof from GoldbachExceptionalTail in the
-- verified community module Conjectures.Goldbach.BinaryShiftExceptionUnion.
set_option maxHeartbeats 2500000 in
theorem laplace_tail_of_measured_count {ι : Type*} (S : Finset ι) (height c : ι → ℝ)
    {a L C : ℝ} (ha : a < 1) (hC : 0 ≤ C) (hc : ∀ j ∈ S, 0 ≤ c j)
    (hcount : ∀ b ≥ L, (∑ j ∈ S.filter (fun j => height j ≤ b), c j) ≤ C * Real.exp (a*b)) :
    (∑ j ∈ S.filter (fun j => L ≤ height j), c j * Real.exp (-height j)) ≤
      C * Real.exp (a + (a-1)*L) / (1 - Real.exp (a-1)) := by
  classical
  let T := S.filter (fun j => L ≤ height j)
  let bin (j : ι) : ℕ := ⌊height j - L⌋₊
  let B := T.image bin
  let r := Real.exp (a-1)
  let A := C * Real.exp (a+(a-1)*L)
  have hA : 0 ≤ A := mul_nonneg hC (Real.exp_pos _).le
  have hr₀ : 0 ≤ r := (Real.exp_pos _).le
  have hr₁ : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hmap : (T : Set ι).MapsTo bin B := fun j hj => mem_image_of_mem _ hj
  have hbin (k : ℕ) (j : ι) (hj : j ∈ T.filter (fun j => bin j = k)) :
      L + (k : ℝ) ≤ height j ∧ height j ≤ L + k + 1 := by
    obtain ⟨hjT, hk⟩ := mem_filter.mp hj
    have hjL := (mem_filter.mp hjT).2
    have h₀ : (bin j : ℝ) ≤ height j - L := Nat.floor_le (sub_nonneg.mpr hjL)
    have h₁ : height j - L < (bin j : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [hk] at h₀ h₁
    exact ⟨by linarith, by linarith⟩
  have hmass (k : ℕ) : (∑ j ∈ T.filter (fun j => bin j = k), c j) ≤
      C * Real.exp (a*(L+k+1)) := by
    have hsub : T.filter (fun j => bin j = k) ⊆ S.filter (fun j => height j ≤ L+k+1) := by
      intro j hj
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hj).1).1, (hbin k j hj).2⟩
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ => hc j (mem_filter.mp hj).1)).trans
      (hcount _ (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  have hgeom := hasSum_geometric_of_lt_one hr₀ hr₁
  change (∑ j ∈ T, c j * Real.exp (-height j)) ≤ A/(1-r)
  calc
    _ = ∑ k ∈ B, ∑ j ∈ T.filter (fun j => bin j = k), c j * Real.exp (-height j) :=
      (sum_fiberwise_of_maps_to hmap _).symm
    _ ≤ ∑ k ∈ B, A * r^k := by
      apply sum_le_sum
      intro k _
      calc
        _ ≤ ∑ j ∈ T.filter (fun j => bin j = k), c j * Real.exp (-(L+k)) := by
          apply sum_le_sum
          intro j hj
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (hbin k j hj).1))
            (hc j (mem_filter.mp (mem_filter.mp hj).1).1)
        _ = (∑ j ∈ T.filter (fun j => bin j = k), c j) * Real.exp (-(L+k)) := by
          rw [sum_mul]
        _ ≤ (C * Real.exp (a*(L+k+1))) * Real.exp (-(L+k)) :=
          mul_le_mul_of_nonneg_right (hmass k) (Real.exp_pos _).le
        _ = A * r^k := by
          dsimp only [A,r]
          simp only [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
          congr 2
          ring
    _ = A * ∑ k ∈ B, r^k := by rw [mul_sum]
    _ ≤ _ := by
      rw [div_eq_mul_inv, ← hgeom.tsum_eq]
      exact mul_le_mul_of_nonneg_left (hgeom.summable.sum_le_tsum _ (fun _ _ => by positivity)) hA

set_option maxHeartbeats 2500000 in
theorem measured_density_sum_le {ι : Type*} (S : Finset ι) (b c : ι → ℝ) {X d H a K : ℝ}
    (hX : 1 < X) (hdH : d ≤ H) (ha₀ : 0 ≤ a) (ha₁ : a < 1) (hK : 0 ≤ K)
    (hc : ∀ i ∈ S, 0 ≤ c i) (hstrip : ∀ i ∈ S, 1-H ≤ b i ∧ b i ≤ 1-d)
    (hdensity : ∀ h ∈ Set.Icc d H,
      (∑ i ∈ S.filter (fun i => 1 - h ≤ b i), c i) ≤ K * X^(2*a*h)) :
    (∑ i ∈ S, c i * X^(2*b i-1)) ≤
      (K*Real.exp a/(1-Real.exp (a-1))) * X^(1-2*(1-a)*d) := by
  classical
  let g : ℝ := 2 * Real.log X
  have hg : 0 < g := mul_pos (by norm_num) (Real.log_pos hX)
  have hXp : 0 < X := zero_lt_one.trans hX
  let gapHeight (i : ι) := (1-b i) * g
  have hL (i : ι) (hi : i ∈ S) : d*g ≤ gapHeight i :=
    mul_le_mul_of_nonneg_right (by linarith [(hstrip i hi).2]) hg.le
  have hfilter : S.filter (fun i => d*g ≤ gapHeight i) = S := Finset.filter_eq_self.mpr hL
  have hcount (t : ℝ) (ht : d*g ≤ t) :
      (∑ i ∈ S.filter (fun i => gapHeight i ≤ t), c i) ≤ K * Real.exp (a*t) := by
    let h := min H (t/g)
    have hdh : d ≤ h := le_min hdH ((le_div_iff₀ hg).mpr ht)
    have hhH : h ≤ H := min_le_left _ _
    have hsub : S.filter (fun i => gapHeight i ≤ t) ⊆ S.filter (fun i => 1-h ≤ b i) := by
      intro i hi
      obtain ⟨hiS, hgap⟩ := mem_filter.mp hi
      have hratio : 1-b i ≤ t/g := (le_div_iff₀ hg).mpr hgap
      have hi' : 1 - b i ≤ h := le_min (by linarith [(hstrip i hiS).1]) hratio
      exact mem_filter.mpr ⟨hiS, by linarith⟩
    have hmass := sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => hc i (mem_filter.mp hi).1)
    refine hmass.trans ((hdensity h ⟨hdh, hhH⟩).trans ?_)
    apply mul_le_mul_of_nonneg_left _ hK
    rw [Real.rpow_def_of_pos hXp]
    apply Real.exp_le_exp.mpr
    have hht : h * g ≤ t := (le_div_iff₀ hg).mp (min_le_right _ _)
    have hpp := mul_le_mul_of_nonneg_left hht ha₀
    dsimp only [g] at hpp
    nlinarith only [hpp]
  have ht := laplace_tail_of_measured_count S gapHeight c ha₁ hK hc hcount
  rw [hfilter] at ht
  have he (i : ι) : X^(2*b i-1) = X * Real.exp (-gapHeight i) := by
    calc
      _ = Real.exp (Real.log X - gapHeight i) := by
        rw [Real.rpow_def_of_pos hXp]
        congr 1
        dsimp only [gapHeight,g]
        ring
      _ = _ := by rw [Real.exp_sub, Real.exp_log hXp, Real.exp_neg, div_eq_mul_inv]
  have hE : X * Real.exp ((a-1)*(d*g)) = X^(1-2*(1-a)*d) := by
    rw [Real.rpow_def_of_pos hXp]
    calc
      _ = Real.exp (Real.log X) * Real.exp ((a-1)*(d*g)) := by rw [Real.exp_log hXp]
      _ = _ := by
        rw [← Real.exp_add]
        congr 1
        dsimp only [g]
        ring
  calc
    _ = X * ∑ i ∈ S, c i * Real.exp (-gapHeight i) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by rw [he]; ring
    _ ≤ X * (K * Real.exp (a+(a-1)*(d*g))/(1-Real.exp (a-1))) :=
      mul_le_mul_of_nonneg_left ht hXp.le
    _ = (K*Real.exp a/(1-Real.exp (a-1))) * (X * Real.exp ((a-1)*(d*g))) := by
      rw [Real.exp_add]
      ring
    _ = _ := by rw [hE]

set_option maxHeartbeats 2500000 in
theorem logarithmic_gap_factor {X c a : ℝ} (hX : 1 < X) :
    X^(1-2*(1-a)*(c*Real.log (Real.log X)/Real.log X)) =
      X * (Real.log X)^(-2*(1-a)*c) := by
  have hp := Real.log_pos hX
  have hx0 := zero_lt_one.trans hX
  rw [Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos hp]
  calc
    _ = Real.exp (Real.log X + Real.log (Real.log X) * (-2*(1-a)*c)) := by
      congr 1
      field_simp
      ring
    _ = _ := by rw [Real.exp_add, Real.exp_log hx0]

end PacketWideFarMoment
end

section
section

open Finset Filter
open scoped BigOperators Topology

namespace PacketFixedWindowMoment

set_option maxHeartbeats 2500000 in
noncomputable def logScale (n : ℝ) : ℝ := 1 + Real.log n

set_option maxHeartbeats 2500000 in
noncomputable def gap (n : ℝ) : ℝ := 930 * Real.log (Real.log n) / Real.log n

set_option maxHeartbeats 2500000 in
theorem damped_density_count {n X Q h T a c b : ℝ}
    (hn : 1 ≤ n) (hXlo : n ^ (99 / 100 : ℝ) / 2 ≤ X)
    (hQ : 1 ≤ Q) (hh : 0 < h) (hScale : Q ^ 2 * X / h ≤ n ^ a)
    (hT : 1 ≤ T) (hc : 0 ≤ c) (hc3 : c ≤ 3) (hca : c * a ≤ 39 / 20)
    (hb : 0 ≤ b) (hb₁ : b ≤ 1 / 2) :
    (Q ^ 2 * T) ^ (c * b) / (max 1 (T * h / X)) ^ 2 ≤
      2 * X ^ ((197 / 100 : ℝ) * b) *
        (max 1 (T * h / X)) ^ (-(1 / 2 : ℝ)) := by
  have hn₀ : 0 < n := zero_lt_one.trans_le hn
  have hX₀ : 0 < X := (half_pos (Real.rpow_pos_of_pos hn₀ _)).trans_le hXlo
  have hQ₀ : 0 < Q := zero_lt_one.trans_le hQ
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  let v := max (1 : ℝ) (T * h / X)
  have hv : 1 ≤ v := le_max_left _ _
  have hv₀ : 0 < v := zero_lt_one.trans_le hv
  have hLogV : 0 ≤ Real.log v := Real.log_nonneg hv
  have hLogN : 0 ≤ Real.log n := Real.log_nonneg hn
  have hLogTwo : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  have hLogXlo := Real.log_le_log (show 0 < n ^ (99 / 100 : ℝ) / 2 by positivity) hXlo
  rw [Real.log_div (Real.rpow_pos_of_pos hn₀ _).ne' two_ne_zero, Real.log_rpow hn₀] at hLogXlo
  have hQsq₀ : 0 < Q ^ 2 := pow_pos hQ₀ 2
  have hLogScale := Real.log_le_log (div_pos (mul_pos hQsq₀ hX₀) hh) hScale
  rw [Real.log_div (mul_pos hQsq₀ hX₀).ne' hh.ne', Real.log_mul hQsq₀.ne' hX₀.ne',
    Real.log_rpow hn₀] at hLogScale
  have hLogT := Real.log_le_log (div_pos (mul_pos hT₀ hh) hX₀)
    (show T * h / X ≤ v from le_max_right _ _)
  rw [Real.log_div (mul_pos hT₀ hh).ne' hX₀.ne', Real.log_mul hT₀.ne' hh.ne'] at hLogT
  have hBase : Real.log (Q ^ 2 * T) ≤ a * Real.log n + Real.log v := by
    rw [Real.log_mul hQsq₀.ne' hT₀.ne']
    linarith only [hLogScale, hLogT]
  have hWeightedBase := mul_le_mul_of_nonneg_left hBase (mul_nonneg hc hb)
  have hWeightedX := mul_le_mul_of_nonneg_left hLogXlo (show 0 ≤ (197 / 100 : ℝ) * b by positivity)
  have hWeightedSlope := mul_le_mul_of_nonneg_right
    (show c * a ≤ (197 / 100 : ℝ) * (99 / 100) by linarith only [hca])
    (mul_nonneg hb hLogN)
  have hCB : c * b ≤ 3 / 2 := by
    have h := mul_le_mul hc3 hb₁ hb (by norm_num : (0 : ℝ) ≤ 3)
    linarith only [h]
  have hWeightedV := mul_le_mul_of_nonneg_right hCB hLogV
  have hWeightedTwo := mul_le_mul_of_nonneg_right
    (show (197 / 100 : ℝ) * b ≤ 1 by linarith only [hb₁]) hLogTwo
  change (Q ^ 2 * T) ^ (c * b) / v ^ 2 ≤ _
  have hBase₀ : 0 < Q ^ 2 * T := mul_pos hQsq₀ hT₀
  have hBasePow := Real.rpow_pos_of_pos hBase₀ (c * b)
  have hXpow := Real.rpow_pos_of_pos hX₀ ((197 / 100 : ℝ) * b)
  have hVpow := Real.rpow_pos_of_pos hv₀ (-(1 / 2 : ℝ))
  apply (Real.log_le_log_iff (div_pos hBasePow (pow_pos hv₀ 2))
    (mul_pos (mul_pos zero_lt_two hXpow) hVpow)).mp
  rw [Real.log_div hBasePow.ne' (pow_pos hv₀ 2).ne', Real.log_rpow hBase₀, Real.log_pow,
    Real.log_mul (mul_pos zero_lt_two hXpow).ne' hVpow.ne',
    Real.log_mul two_ne_zero hXpow.ne', Real.log_rpow hX₀, Real.log_rpow hv₀]
  push_cast
  nlinarith only [hWeightedBase, hWeightedX, hWeightedSlope, hWeightedV, hWeightedTwo]

set_option maxHeartbeats 2500000 in
theorem damped_linear_count {n X Q h T : ℝ}
    (hn : 0 < n) (hX : 0 < X) (hh : 0 < h)
    (hBand : n ^ (1 / 5 : ℝ) * Q ^ 2 ≤ h) :
    Q ^ 2 * T / (max 1 (T * h / X)) ^ 2 / X ≤ n ^ (-(1 / 5 : ℝ)) := by
  let v := max (1 : ℝ) (T * h / X)
  have hv : 1 ≤ v := le_max_left _ _
  have hv₀ : 0 < v := zero_lt_one.trans_le hv
  have hTle : T * h / X ≤ v := le_max_right _ _
  have hnPow : 0 ≤ n ^ (-(1 / 5 : ℝ)) := Real.rpow_nonneg hn.le _
  change Q ^ 2 * T / v ^ 2 / X ≤ _
  calc
    _ = (Q ^ 2 * (T * h / X)) / (h * v ^ 2) := by
      field_simp [hX.ne', hh.ne', hv₀.ne'] <;> ring
    _ ≤ (Q ^ 2 * v) / (h * v ^ 2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hTle (sq_nonneg _)) (by positivity)
    _ = Q ^ 2 / (h * v) := by field_simp [hh.ne', hv₀.ne'] <;> ring
    _ ≤ Q ^ 2 / h :=
      div_le_div_of_nonneg_left (sq_nonneg _) hh (le_mul_of_one_le_right hh.le hv)
    _ ≤ _ := by
      apply (div_le_iff₀ hh).2
      calc
        _ = n ^ (-(1 / 5 : ℝ)) * (n ^ (1 / 5 : ℝ) * Q ^ 2) := by
          rw [← mul_assoc, ← Real.rpow_add hn, neg_add_cancel, Real.rpow_zero, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left hBand hnPow

set_option maxHeartbeats 2500000 in
theorem high_attenuation {n X h T : ℝ}
    (hn : 0 < n) (hX : 0 < X) (hXhi : X ≤ n) (hh : n ^ (7 / 20 : ℝ) ≤ h)
    (hT : n ≤ T) :
    (max 1 (T * h / X)) ^ (-(1 / 2 : ℝ)) ≤ n ^ (-(7 / 40 : ℝ)) := by
  have hp : 0 < n ^ (7 / 20 : ℝ) := Real.rpow_pos_of_pos hn _
  have hv : n ^ (7 / 20 : ℝ) ≤ max 1 (T * h / X) := by
    refine le_trans ?_ (le_max_right _ _)
    apply (le_div_iff₀ hX).2
    calc
      n ^ (7 / 20 : ℝ) * X ≤ n ^ (7 / 20 : ℝ) * T :=
        mul_le_mul_of_nonneg_left (hXhi.trans hT) hp.le
      _ ≤ h * T := mul_le_mul_of_nonneg_right hh (hn.le.trans hT)
      _ = T * h := mul_comm _ _
  calc
    _ ≤ (n ^ (7 / 20 : ℝ)) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hp hv (by norm_num)
    _ = _ := by rw [← Real.rpow_mul hn.le]; norm_num

set_option maxHeartbeats 2500000 in
theorem cutoff_gap_power_le {n X : ℝ}
    (hn : 0 < n) (hLog : 50 ≤ Real.log n)
    (hXlo : n ^ (99 / 100 : ℝ) / 2 ≤ X) :
    X ^ (-(3 / 100 : ℝ) * gap n) ≤ (2 : ℝ) ^ 27 / (logScale n) ^ 27 := by
  have hL : 0 < Real.log n := by linarith
  have hScale : 0 < logScale n := by unfold logScale; linarith
  have hX₀ : 0 < X := (half_pos (Real.rpow_pos_of_pos hn _)).trans_le hXlo
  have hLogX := Real.log_le_log (show 0 < n ^ (99 / 100 : ℝ) / 2 by positivity) hXlo
  rw [Real.log_div (Real.rpow_pos_of_pos hn _).ne' two_ne_zero, Real.log_rpow hn] at hLogX
  have hLogTwo : Real.log (2 : ℝ) ≤ 1 := by
    convert Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) using 1 <;> norm_num
  have hLogX' : (97 / 100 : ℝ) * Real.log n ≤ Real.log X := by
    linarith only [hLog, hLogTwo, hLogX]
  have hGap : 0 ≤ gap n := by
    unfold gap
    exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))) hL.le
  have hGapIdentity : gap n * Real.log n = 930 * Real.log (Real.log n) := by
    unfold gap
    exact div_mul_cancel₀ _ hL.ne'
  have hScaleLog : logScale n / 2 ≤ Real.log n := by unfold logScale; linarith
  calc
    _ ≤ (Real.log n) ^ (-(27 : ℝ)) := by
      rw [Real.rpow_def_of_pos hX₀, Real.rpow_def_of_pos hL]
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonpos_left hLogX'
        (show -(3 / 100 : ℝ) * gap n ≤ 0 from
          mul_nonpos_of_nonpos_of_nonneg (by norm_num) hGap)
      nlinarith only [h, hGapIdentity, Real.log_nonneg (show 1 ≤ Real.log n by linarith)]
    _ ≤ (logScale n / 2) ^ (-(27 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (half_pos hScale) hScaleLog (by norm_num)
    _ = _ := by
      rw [Real.rpow_neg (half_pos hScale).le]
      rw [show (27 : ℝ) = (27 : ℕ) by norm_num, Real.rpow_natCast, div_pow]
      exact inv_div _ _

set_option maxHeartbeats 2500000 in
theorem moment_without_base {ι : Type*} (S : Finset ι) (b c : ι → ℝ)
    {X d H a K : ℝ}
    (hX : 1 < X) (hdH : d ≤ H) (ha₀ : 0 ≤ a) (ha₁ : a < 1) (hK : 0 ≤ K)
    (hc : ∀ i ∈ S, 0 ≤ c i) (hstrip : ∀ i ∈ S, 1-H ≤ b i ∧ b i ≤ 1-d)
    (hdensity : ∀ h ∈ Set.Icc d H,
      (∑ i ∈ S.filter (fun i => 1 - h ≤ b i), c i) ≤ K * X^(2*a*h)) :
    (∑ i ∈ S, c i * X^(2*b i-2)) ≤
      (K*Real.exp a/(1-Real.exp (a-1))) * X^(-2*(1-a)*d) := by
  have hX₀ : 0 < X := zero_lt_one.trans hX
  have h := PacketWideFarMoment.measured_density_sum_le S b c hX hdH ha₀ ha₁ hK hc hstrip hdensity
  apply (mul_le_mul_iff_right₀ hX₀).mp
  calc
    _ = ∑ i ∈ S, c i * X^(2*b i-1) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      calc
        _ = c i * (X ^ (2 * b i - 2) * X ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = _ := by rw [← Real.rpow_add hX₀, show 2 * b i - 2 + 1 = 2 * b i - 1 by ring]
    _ ≤ _ := h
    _ = _ := by
      have he : X ^ (1 - 2 * (1 - a) * d) = X ^ (-2 * (1 - a) * d) * X := by
        calc
          _ = X ^ (-2 * (1 - a) * d + 1) := by congr 1; ring
          _ = X ^ (-2 * (1 - a) * d) * X ^ (1 : ℝ) := Real.rpow_add hX₀ _ _
          _ = _ := by rw [Real.rpow_one]
      rw [he]
      ring

end PacketFixedWindowMoment

end
end

section
section

open Finset Filter
open scoped BigOperators Topology

namespace PacketFixedWindowMoment

set_option maxHeartbeats 2500000 in
noncomputable def momentConstant : ℝ :=
  Real.exp (197 / 200 : ℝ) / (1 - Real.exp ((197 / 200 : ℝ) - 1))

set_option maxHeartbeats 2500000 in
theorem momentConstant_nonneg : 0 ≤ momentConstant := by
  unfold momentConstant
  exact div_nonneg (Real.exp_pos _).le
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))).le

set_option maxHeartbeats 2500000 in
theorem box_moment_le {ι : Type*} (S : Finset ι) (β : ι → ℝ)
    {n X Q h T a c D : ℝ}
    (hn : 1 ≤ n) (hX : 1 < X) (hXhi : X ≤ n) (hXlo : n ^ (99 / 100 : ℝ) / 2 ≤ X)
    (hQ : 1 ≤ Q) (hT : 1 ≤ T)
    (hh₁ : n ^ (7 / 20 : ℝ) ≤ h) (hh₂ : n ^ (1 / 5 : ℝ) * Q ^ 2 ≤ h)
    (hScale : Q ^ 2 * X / h ≤ n ^ a)
    (hc : 0 ≤ c) (hc3 : c ≤ 3) (hca : c * a ≤ 39 / 20) (hD : 0 ≤ D)
    (hLog : 50 ≤ Real.log n) (hGapSmall : gap n ≤ 1 / 2)
    (hLeftSaving : n ^ (-(1 / 5 : ℝ)) ≤ 1 / (logScale n) ^ 15)
    (hHighSaving : n ^ (-(7 / 40 : ℝ)) ≤ 1 / (logScale n) ^ 27)
    (hβ : ∀ i ∈ S, β i ≤ 1)
    (hExclude : (∀ i ∈ S, β i ≤ 1 - gap n) ∨ n ≤ T)
    (hTotal : (S.card : ℝ) ≤ D * logScale n * (Q ^ 2 * T))
    (hCount : ∀ b ∈ Set.Icc 0 (1 / 2 : ℝ),
      ((S.filter (fun i => 1 - b ≤ β i)).card : ℝ) ≤
        D * (logScale n) ^ 13 * (Q ^ 2 * T) ^ (c * b)) :
    (∑ i ∈ S, X ^ (2 * β i - 2)) / (max 1 (T * h / X)) ^ 2 ≤
      (D * (1 + (2 : ℝ) ^ 28 * momentConstant)) / (logScale n) ^ 14 := by
  classical
  let L := logScale n
  let v := max (1 : ℝ) (T * h / X)
  let w := (v ^ 2)⁻¹
  let Slo := S.filter (fun i => β i < 1 / 2)
  let Shi := S.filter (fun i => ¬ β i < 1 / 2)
  have hn₀ : 0 < n := zero_lt_one.trans_le hn
  have hX₀ : 0 < X := zero_lt_one.trans hX
  have hh : 0 < h := (Real.rpow_pos_of_pos hn₀ _).trans_le hh₁
  have hL₀ : 0 < L := by dsimp [L, logScale]; linarith
  have hv : 1 ≤ v := le_max_left _ _
  have hv₀ : 0 ≤ v := zero_le_one.trans hv
  have hw : 0 ≤ w := inv_nonneg.mpr (sq_nonneg v)
  have hSlo : Slo ⊆ S := filter_subset _ _
  have hShi : Shi ⊆ S := filter_subset _ _
  have hLoCard : (Slo.card : ℝ) ≤ D * L * (Q ^ 2 * T) :=
    (show (Slo.card : ℝ) ≤ S.card by exact_mod_cast (card_le_card hSlo)).trans hTotal
  have hLow : (∑ i ∈ Slo, w * X ^ (2 * β i - 2)) ≤ D / L ^ 14 := by
    calc
      _ ≤ ∑ _i ∈ Slo, w * X ^ (-(1 : ℝ)) := by
        apply sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hX.le (by linarith only [(mem_filter.mp hi).2])) hw
      _ = (Slo.card : ℝ) * (w * X ^ (-(1 : ℝ))) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (D * L * (Q ^ 2 * T)) * (w * X ^ (-(1 : ℝ))) :=
        mul_le_mul_of_nonneg_right hLoCard (mul_nonneg hw (Real.rpow_nonneg hX₀.le _))
      _ = D * L * (Q ^ 2 * T / v ^ 2 / X) := by
        rw [Real.rpow_neg hX₀.le, Real.rpow_one]
        dsimp [w]
        ring
      _ ≤ D * L * n ^ (-(1 / 5 : ℝ)) :=
        mul_le_mul_of_nonneg_left (damped_linear_count hn₀ hX₀ hh hh₂) (mul_nonneg hD hL₀.le)
      _ ≤ D * L * (1 / L ^ 15) := mul_le_mul_of_nonneg_left hLeftSaving (mul_nonneg hD hL₀.le)
      _ = _ := by field_simp [hL₀.ne'] <;> ring
  let d := if n ≤ T then 0 else gap n
  have hd₀ : 0 ≤ d := by
    dsimp only [d]
    split_ifs
    · rfl
    · unfold gap
      exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith only [hLog])))
        (by linarith only [hLog])
  have hd₁ : d ≤ 1 / 2 := by
    dsimp only [d]
    split_ifs
    · norm_num
    · exact hGapSmall
  have hStrip (i : ι) (hi : i ∈ Shi) : 1 - (1 / 2 : ℝ) ≤ β i ∧ β i ≤ 1 - d := by
    constructor
    · have h := le_of_not_gt (mem_filter.mp hi).2
      linarith only [h]
    · dsimp only [d]
      by_cases hHigh : n ≤ T
      · rw [if_pos hHigh, sub_zero]
        exact hβ i (hShi hi)
      · rw [if_neg hHigh]
        exact (hExclude.resolve_right hHigh) i (hShi hi)
  let K := 2 * D * L ^ 13 * v ^ (-(1 / 2 : ℝ))
  have hK : 0 ≤ K := by
    dsimp only [K]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hD) (pow_nonneg hL₀.le _))
      (Real.rpow_nonneg hv₀ _)
  have hMass (b : ℝ) (hb : b ∈ Set.Icc d (1 / 2 : ℝ)) :
      (∑ _i ∈ Shi.filter (fun i => 1-b ≤ β i), w) ≤
        K * X ^ (2 * (197 / 200 : ℝ) * b) := by
    have hb₀ := hd₀.trans hb.1
    have hsub : Shi.filter (fun i => 1-b ≤ β i) ⊆ S.filter (fun i => 1-b ≤ β i) := by
      intro i hi
      exact mem_filter.mpr ⟨hShi (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩
    have hcard : ((Shi.filter (fun i => 1-b ≤ β i)).card : ℝ) ≤
        D * L ^ 13 * (Q ^ 2 * T) ^ (c * b) :=
      (show ((Shi.filter (fun i => 1-b ≤ β i)).card : ℝ) ≤
        (S.filter (fun i => 1-b ≤ β i)).card by exact_mod_cast (card_le_card hsub)).trans
          (hCount b ⟨hb₀, hb.2⟩)
    calc
      _ = ((Shi.filter (fun i => 1-b ≤ β i)).card : ℝ) * w := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (D * L ^ 13 * (Q ^ 2 * T) ^ (c * b)) * w := mul_le_mul_of_nonneg_right hcard hw
      _ = D * L ^ 13 * ((Q ^ 2 * T) ^ (c * b) / v ^ 2) := by dsimp [w]; ring
      _ ≤ D * L ^ 13 * (2 * X ^ ((197 / 100 : ℝ) * b) * v ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (damped_density_count hn hXlo hQ hh hScale hT hc hc3 hca hb₀ hb.2)
          (mul_nonneg hD (pow_nonneg hL₀.le _))
      _ = _ := by
        dsimp only [K]
        rw [show (2 : ℝ) * (197 / 200 : ℝ) = 197 / 100 by norm_num]
        ring
  have hMom := moment_without_base Shi β (fun _ => w) hX hd₁
    (show (0 : ℝ) ≤ 197 / 200 by norm_num) (show (197 / 200 : ℝ) < 1 by norm_num)
    hK (fun _ _ => hw) hStrip hMass
  have hDecay : v ^ (-(1 / 2 : ℝ)) * X ^ (-(3 / 100 : ℝ) * d) ≤ (2 : ℝ) ^ 27 / L ^ 27 := by
    by_cases hHigh : n ≤ T
    · dsimp only [d]
      rw [if_pos hHigh, mul_zero, Real.rpow_zero, mul_one]
      apply (high_attenuation hn₀ hX₀ hXhi hh₁ hHigh).trans (hHighSaving.trans ?_)
      exact div_le_div_of_nonneg_right (by norm_num) (pow_nonneg hL₀.le _)
    · dsimp only [d]
      rw [if_neg hHigh]
      have hV : v ^ (-(1 / 2 : ℝ)) ≤ 1 :=
        (Real.rpow_le_rpow_of_exponent_le hv (by norm_num : -(1 / 2 : ℝ) ≤ 0)).trans_eq
          (Real.rpow_zero _)
      calc
        _ ≤ 1 * X ^ (-(3 / 100 : ℝ) * gap n) :=
          mul_le_mul_of_nonneg_right hV (Real.rpow_nonneg hX₀.le _)
        _ ≤ _ := by simpa only [one_mul] using cutoff_gap_power_le hn₀ hLog hXlo
  have hUp : (∑ i ∈ Shi, w * X ^ (2 * β i - 2)) ≤ D * (2 : ℝ)^28 * momentConstant / L ^ 14 := by
    calc
      _ ≤ (K * Real.exp (197 / 200 : ℝ) / (1 - Real.exp ((197 / 200 : ℝ) - 1))) *
          X ^ (-(3 / 100 : ℝ) * d) := by
        simpa only [show -2 * (1 - (197 / 200 : ℝ)) = -(3 / 100 : ℝ) by norm_num] using hMom
      _ = (2 * D * L ^ 13 * momentConstant) *
          (v ^ (-(1 / 2 : ℝ)) * X ^ (-(3 / 100 : ℝ) * d)) := by
        dsimp only [K, momentConstant]
        ring
      _ ≤ (2 * D * L ^ 13 * momentConstant) * ((2 : ℝ) ^ 27 / L ^ 27) :=
        mul_le_mul_of_nonneg_left hDecay
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hD) (pow_nonneg hL₀.le _))
            momentConstant_nonneg)
      _ = _ := by field_simp [hL₀.ne'] <;> ring
  change (∑ i ∈ S, X ^ (2 * β i - 2)) / v ^ 2 ≤ _
  have hsum : (∑ i ∈ S, X ^ (2 * β i - 2)) / v ^ 2 =
      ∑ i ∈ S, w * X ^ (2 * β i - 2) := by
    rw [div_eq_mul_inv, ← mul_sum]
    exact mul_comm _ _
  rw [hsum, ← sum_filter_add_sum_filter_not S (fun i => β i < 1 / 2)]
  calc
    _ ≤ D / L ^ 14 + D * (2 : ℝ)^28 * momentConstant / L ^ 14 := add_le_add hLow hUp
    _ = _ := by dsimp only [L]; ring

end PacketFixedWindowMoment

end
end

section
section

open Finset Filter
open scoped BigOperators Topology

namespace PacketFixedWindowMoment

set_option maxHeartbeats 2500000 in
theorem eventually_power_saving (m : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ n : ℝ in atTop, n ^ (-κ) ≤ 1 / (logScale n) ^ m := by
  have hLittle := (isLittleO_log_rpow_rpow_atTop (m : ℝ) hκ).def
    (show 0 < (1 / 2 : ℝ) ^ m by positivity)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ), hLittle] with n hn hLog h
  have hLog₀ : 0 ≤ Real.log n := zero_le_one.trans hLog
  have hL : 0 < logScale n := by unfold logScale; linarith only [hLog]
  have hn₀ : 0 < n := zero_lt_one.trans_le hn
  simp only [Real.rpow_natCast, Real.norm_eq_abs] at h
  rw [abs_of_nonneg (pow_nonneg hLog₀ _), abs_of_nonneg (Real.rpow_nonneg hn₀.le _)] at h
  have hPow : (logScale n) ^ m ≤ n ^ κ := by
    calc
      _ ≤ (2 * Real.log n) ^ m :=
        pow_le_pow_left₀ hL.le (by unfold logScale; linarith only [hLog]) m
      _ = (2 : ℝ) ^ m * (Real.log n) ^ m := by rw [mul_pow]
      _ ≤ (2 : ℝ)^m * ((1 / 2 : ℝ)^m * n^κ) :=
        mul_le_mul_of_nonneg_left h (pow_nonneg (by norm_num) _)
      _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num
  rw [Real.rpow_neg hn₀.le, one_div]
  exact inv_anti₀ (pow_pos hL _) hPow

set_option maxHeartbeats 2500000 in
theorem eventually_gap_small : ∀ᶠ n : ℝ in atTop, gap n ≤ 1 / 2 := by
  have hBase : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hGap : Tendsto gap atTop (𝓝 0) := by
    have he : gap = fun x : ℝ => 930 * (Real.log (Real.log x) / Real.log x) := by
      funext x
      exact mul_div_assoc _ _ _
    rw [he]
    simpa only [mul_zero, Function.comp_apply] using
      (hBase.comp Real.tendsto_log_atTop).const_mul (930 : ℝ)
  exact hGap.eventually_le_const (by norm_num)

set_option maxHeartbeats 2500000 in
theorem log_ordinate_scale_le {n Q T : ℝ}
    (hn : 1 ≤ n) (hQ : 1 ≤ Q) (hQhi : Q ≤ n)
    (hT : 0 < T) (hThi : T ≤ 64 * n ^ 3) :
    1 + Real.log (Q * T) ≤ 7 * logScale n := by
  have hn₀ : 0 < n := zero_lt_one.trans_le hn
  have hQ₀ : 0 < Q := zero_lt_one.trans_le hQ
  have hProd : Q * T ≤ 64 * n ^ 4 := by
    calc
      _ ≤ n * (64 * n ^ 3) := mul_le_mul hQhi hThi hT.le (zero_le_one.trans hn)
      _ = _ := by ring
  have hLogProd := Real.log_le_log (mul_pos hQ₀ hT) hProd
  rw [Real.log_mul (by norm_num : (64 : ℝ) ≠ 0) (pow_pos hn₀ _).ne', Real.log_pow] at hLogProd
  have hLogTwo : Real.log (2 : ℝ) ≤ 1 := by
    convert Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) using 1 <;> norm_num
  have hLog64 : Real.log (64 : ℝ) ≤ 6 := by
    rw [show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, Real.log_pow]
    norm_num
    linarith only [hLogTwo]
  norm_num at hLogProd
  unfold logScale
  linarith only [hLogProd, hLog64, Real.log_nonneg hn]

set_option maxHeartbeats 2500000 in
theorem dyadic_length_le {n : ℝ} {K : ℕ} (hn : 1 ≤ n)
    (hK : (2 : ℝ) ^ (K + 1) ≤ 64 * n ^ 3) :
    ((K + 1 : ℕ) : ℝ) ≤ (6 + 3 / Real.log 2) * logScale n := by
  have hn₀ : 0 < n := zero_lt_one.trans_le hn
  have hLogTwo : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hLogPow := Real.log_le_log (show 0 < (2 : ℝ) ^ (K + 1) by positivity) hK
  rw [Real.log_pow, Real.log_mul (by norm_num : (64 : ℝ) ≠ 0) (pow_pos hn₀ _).ne',
    show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, Real.log_pow, Real.log_pow] at hLogPow
  push_cast at hLogPow
  have hmid : ((K + 1 : ℕ) : ℝ) ≤ (6 * Real.log 2 + 3 * Real.log n) / Real.log 2 := by
    apply (le_div_iff₀ hLogTwo).2
    push_cast
    nlinarith only [hLogPow]
  calc
    _ ≤ _ := hmid
    _ = 6 + (3 / Real.log 2) * Real.log n := by field_simp [hLogTwo.ne'] <;> ring
    _ ≤ _ := by
      have h := mul_nonneg (show (0 : ℝ) ≤ 6 by norm_num) (Real.log_nonneg hn)
      have hOther := div_nonneg (show (0 : ℝ) ≤ 3 by norm_num) hLogTwo.le
      unfold logScale
      nlinarith only [h, hOther]

end PacketFixedWindowMoment

end
end

section
section

open Finset MeasureTheory
open scoped BigOperators Interval

namespace PacketFixedWindowMoment

set_option maxHeartbeats 2500000 in
noncomputable def windowConstant (D : ℝ) : ℝ :=
  520 * 39200 * (6 + 3 / Real.log 2)^2 * (D * (1 + 2^28 * momentConstant))

set_option maxHeartbeats 2500000 in
theorem windowConstant_nonneg {D : ℝ} (hD : 0 ≤ D) :
    0 ≤ windowConstant D := by
  unfold windowConstant
  have := momentConstant_nonneg
  positivity

/- Sum the window energies separately in each character and then over the dyadic ordinates. -/
set_option maxHeartbeats 2500000 in
theorem dyadic_energy_le {α ι : Type*} (F : Finset α) (S : α → Finset ι)
    (ρ : α → ι → ℂ) (K : ℕ) {n X Q h a c D : ℝ}
    (hn : 1 ≤ n) (hX : 1 < X) (hXhi : X ≤ n) (hXlo : n ^ (99 / 100 : ℝ) / 2 ≤ X)
    (hQ : 1 ≤ Q) (hhX : h ≤ X)
    (hh₁ : n ^ (7 / 20 : ℝ) ≤ h) (hh₂ : n ^ (1 / 5 : ℝ) * Q ^ 2 ≤ h)
    (hScale : Q ^ 2 * X / h ≤ n ^ a)
    (hc : 0 ≤ c) (hc3 : c ≤ 3) (hca : c * a ≤ 39 / 20) (hD : 0 ≤ D)
    (hLog : 50 ≤ Real.log n) (hGapSmall : gap n ≤ 1 / 2)
    (hLeftSaving : n ^ (-(1 / 5 : ℝ)) ≤ 1 / (logScale n) ^ 15)
    (hHighSaving : n ^ (-(7 / 40 : ℝ)) ≤ 1 / (logScale n) ^ 27)
    (hK : (2 : ℝ) ^ (K + 1) ≤ 64 * n ^ 3)
    (hρ : ∀ χ ∈ F, ∀ i ∈ S χ, 0 < (ρ χ i).re ∧ (ρ χ i).re ≤ 1)
    (hCap : ∀ χ ∈ F, ∀ i ∈ S χ, |(ρ χ i).im| ≤ (2 : ℝ) ^ (K + 1))
    (hExclude : ∀ χ ∈ F, ∀ i ∈ S χ, |(ρ χ i).im| ≤ 2 * n → (ρ χ i).re ≤ 1 - gap n)
    (hRow : ∀ χ ∈ F, ∀ i ∈ S χ,
      (∑ j ∈ S χ, 1 / (1 + |(ρ χ i).im - (ρ χ j).im|)) ≤ 39200 * (logScale n)^2)
    (hTotal : ∀ k ∈ range (K + 1),
      (∑ χ ∈ F, ((V6b.Vpt (S χ) (fun i => (ρ χ i).im) k).card : ℝ)) ≤
        D * logScale n * (Q^2 * (2 : ℝ)^k))
    (hCount : ∀ k ∈ range (K + 1), ∀ b ∈ Set.Icc 0 (1 / 2 : ℝ),
      (∑ χ ∈ F, (((V6b.Vpt (S χ) (fun i => (ρ χ i).im) k).filter
        (fun i => 1 - b ≤ (ρ χ i).re)).card : ℝ)) ≤
          D * (logScale n)^13 * (Q^2 * (2 : ℝ)^k)^(c*b)) :
    (∑ χ ∈ F, ∫ y in X..2*X, ‖∑ i ∈ S χ, V1e.Ve y h (ρ χ i)‖^2) ≤
      windowConstant D * h^2 * X / (logScale n)^10 := by
  classical
  let L := logScale n
  let R := 39200 * L^2
  let B := 520 * 39200 * h^2 * X * (D * (1 + 2^28 * momentConstant)) / L^12
  let bin (k : ℕ) (χ : α) := V6b.Vpt (S χ) (fun i => (ρ χ i).im) k
  let f (k : ℕ) (χ : α) (y : ℝ) := ∑ i ∈ bin k χ, V1e.Ve y h (ρ χ i)
  let E (k : ℕ) := ∑ χ ∈ F, ∫ y in X..2*X, ‖f k χ y‖^2
  have hX₀ : 0 < X := zero_lt_one.trans hX
  have hh₀ : 0 < h := (Real.rpow_pos_of_pos (zero_lt_one.trans_le hn) _).trans_le hh₁
  have hL : 0 < L := by dsimp [L, logScale]; linarith only [hLog]
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hB : 0 ≤ B := by
    dsimp only [B]
    have := momentConstant_nonneg
    positivity
  have hbSub (k : ℕ) (χ : α) : bin k χ ⊆ S χ := filter_subset _ _
  have hbEnergy (k : ℕ) (hk : k ∈ range (K + 1)) : E k ≤ B := by
    let T := (2 : ℝ)^k
    let v := max 1 (T * h / X)
    let I := F.sigma (bin k)
    have hT : 1 ≤ T := one_le_pow₀ (by norm_num)
    have hβ (j : Sigma fun _ : α => ι) (hj : j ∈ I) : (ρ j.1 j.2).re ≤ 1 := by
      obtain ⟨hχ, hi⟩ := mem_sigma.mp hj
      exact (hρ j.1 hχ j.2 (hbSub k j.1 hi)).2
    have hEx : (∀ j ∈ I, (ρ j.1 j.2).re ≤ 1 - gap n) ∨ n ≤ T := by
      by_cases hHigh : n ≤ T
      · exact Or.inr hHigh
      left
      intro j hj
      obtain ⟨hχ, hi⟩ := mem_sigma.mp hj
      have hUp : |(ρ j.1 j.2).im| ≤ 2*T := by
        simpa only [T, pow_succ, mul_comm] using (mem_filter.mp hi).2.1
      exact hExclude _ hχ _ (hbSub k _ hi)
        (hUp.trans (mul_le_mul_of_nonneg_left (le_of_not_ge hHigh) (by norm_num)))
    have hTC : (I.card : ℝ) ≤ D * L * (Q^2 * T) := by
      simpa only [I, card_sigma, Nat.cast_sum] using hTotal k hk
    have hDC (b : ℝ) (hb : b ∈ Set.Icc 0 (1/2 : ℝ)) :
        ((I.filter (fun j => 1-b ≤ (ρ j.1 j.2).re)).card : ℝ) ≤
          D * L^13 * (Q^2 * T)^(c*b) := by
      have he : I.filter (fun j => 1-b ≤ (ρ j.1 j.2).re) =
          F.sigma (fun χ => (bin k χ).filter (fun i => 1-b ≤ (ρ χ i).re)) := by
        ext ⟨χ, i⟩
        simp only [I, mem_filter, mem_sigma, and_assoc]
      rw [he, card_sigma, Nat.cast_sum]
      exact hCount k hk b hb
    have hMass := box_moment_le I (fun j => (ρ j.1 j.2).re) hn hX hXhi hXlo hQ hT
      hh₁ hh₂ hScale hc hc3 hca hD hLog hGapSmall hLeftSaving hHighSaving hβ hEx hTC hDC
    have hMass' : (∑ χ ∈ F, ∑ i ∈ bin k χ, X ^ (2 * (ρ χ i).re - 2)) / v^2 ≤
        D * (1 + 2^28 * momentConstant) / L^14 := by
      simpa only [I, sum_sigma] using hMass
    have hEach (χ : α) (hχ : χ ∈ F) :
        (∫ y in X..2*X, ‖f k χ y‖^2) ≤
          520*h^2*X*R / v^2 * (∑ i ∈ bin k χ, X^(2*(ρ χ i).re-2)) := by
      apply PacketFixedZeroWindow.window_energy_le (bin k χ) (ρ χ) X h T R
        hX₀ hh₀ hhX (zero_lt_one.trans_le hT) hR
      · exact fun i hi => (hρ χ hχ i (hbSub k χ hi)).1
      · exact fun i hi => (hρ χ hχ i (hbSub k χ hi)).2
      · intro hLarge i hi
        rcases (mem_filter.mp hi).2.2 with hZero | hLower
        · have hRatio := (div_le_one hX₀).2 hhX
          simp only [T, hZero, pow_zero, one_mul] at hLarge
          exact False.elim ((not_lt_of_ge hRatio) hLarge)
        · exact hLower.le
      · intro i hi
        exact (sum_le_sum_of_subset_of_nonneg (hbSub k χ)
          (fun j _ _ => div_nonneg zero_le_one (by positivity))).trans
            (hRow χ hχ i (hbSub k χ hi))
    calc
      E k ≤ ∑ χ ∈ F, 520*h^2*X*R / v^2 * (∑ i ∈ bin k χ, X^(2*(ρ χ i).re-2)) :=
        sum_le_sum hEach
      _ = 520*h^2*X*R * ((∑ χ ∈ F, ∑ i ∈ bin k χ, X^(2*(ρ χ i).re-2)) / v^2) := by
        rw [← mul_sum]
        ring
      _ ≤ 520*h^2*X*R * (D * (1 + 2^28 * momentConstant) / L^14) :=
        mul_le_mul_of_nonneg_left hMass' (by positivity)
      _ = B := by dsimp only [B, R]; field_simp [hL.ne']
  let N := ((K + 1 : ℕ) : ℝ)
  let J := 6 + 3 / Real.log 2
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hN' : N ≤ J * L := dyadic_length_le hn hK
  have hFamily (χ : α) (hχ : χ ∈ F) :
      (∫ y in X..2*X, ‖∑ i ∈ S χ, V1e.Ve y h (ρ χ i)‖^2) ≤
        N * (∑ k ∈ range (K + 1), ∫ y in X..2*X, ‖f k χ y‖^2) := by
    have he (y : ℝ) : (∑ i ∈ S χ, V1e.Ve y h (ρ χ i)) =
        ∑ k ∈ range (K + 1), f k χ y :=
      V6b.V9u (S χ) (fun i => (ρ χ i).im) (fun i => V1e.Ve y h (ρ χ i)) K (hCap χ hχ)
    simp_rw [he]
    have hXX : X ≤ 2*X := by linarith only [hX₀]
    simpa only [card_range] using
      V6b.V1dr (range (K + 1)) (fun k => f k χ) X hX₀.le (fun k _ =>
        ((V6b.V6e (bin k χ) (ρ χ) X h hX₀ hh₀.le hhX).norm.pow 2).intervalIntegrable_of_Icc hXX)
  calc
    _ ≤ ∑ χ ∈ F, N * (∑ k ∈ range (K + 1), ∫ y in X..2*X, ‖f k χ y‖^2) := sum_le_sum hFamily
    _ = N * ∑ k ∈ range (K + 1), E k := by
      simp only [E, mul_sum]
      exact sum_comm
    _ ≤ N * (∑ _k ∈ range (K + 1), B) := mul_le_mul_of_nonneg_left (sum_le_sum hbEnergy) hN
    _ = N^2 * B := by rw [sum_const, nsmul_eq_mul, card_range]; dsimp only [N]; ring
    _ ≤ (J * L)^2 * B := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hN hN' _) hB
    _ = _ := by dsimp only [J, B, L, windowConstant]; field_simp [hL.ne']

end PacketFixedWindowMoment

end
end

section
section

open Finset MeasureTheory
open scoped BigOperators Interval

namespace PacketFixedWindowMoment

set_option maxHeartbeats 2500000 in
theorem cutoff_dyadic_bounds (n : ℕ) (hn : 1 ≤ n) :
    let K := 3 * Nat.log 2 n + 5
    8 * (n : ℝ)^3 ≤ (2 : ℝ)^(K + 1) ∧ (2 : ℝ)^(K + 1) ≤ 64 * (n : ℝ)^3 := by
  let s := Nat.log 2 n
  have hLower : (n : ℝ) ≤ (2 : ℝ)^(s+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (show 1 < (2 : ℕ) by decide) n).le
  have hUpper : (2 : ℝ)^s ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  change 8 * (n : ℝ)^3 ≤ (2 : ℝ)^(3*s+5+1) ∧ (2 : ℝ)^(3*s+5+1) ≤ 64 * (n : ℝ)^3
  constructor
  · calc
      _ ≤ 8 * ((2 : ℝ)^(s+1))^3 := by gcongr
      _ = _ := by
        conv_rhs => rw [show 3*s+5+1 = (s+1)*3+3 by omega, pow_add, pow_mul]
        norm_num
        ring
  · calc
      _ = 64 * ((2 : ℝ)^s)^3 := by
        rw [show 3*s+5+1 = s*3+6 by omega, pow_add, pow_mul]
        norm_num
        ring
      _ ≤ _ := by gcongr

set_option maxHeartbeats 2500000 in
theorem smoothed_family_energy_le {α ι : Type*} (F : Finset α) (S : α → Finset ι)
    (ρ : α → ι → ℂ) (X h δ A : ℝ) (hX : 0 < X) (hh : 0 ≤ h)
    (hhX : h ≤ X/2) (hδ : 0 < δ) (hδX : δ ≤ X/2)
    (hE : ∀ Z ∈ ({X/2, X} : Set ℝ),
      (∑ χ ∈ F, ∫ y in Z..2*Z, ‖∑ i ∈ S χ, V1e.Ve y h (ρ χ i)‖^2) ≤ A*Z) :
    (∑ χ ∈ F, ∫ y in X..2*X,
      ‖V6i.V3q (fun u => ∑ i ∈ S χ, V1e.Ve u h (ρ χ i)) δ y‖^2) ≤ (3/2)*A*X := by
  have hAl := hE (X/2) (by simp)
  have hAr := hE X (by simp)
  have he : 2*(X/2) = X := by ring
  rw [he] at hAl
  calc
    _ ≤ ∑ χ ∈ F, ((∫ y in X/2..X, ‖∑ i ∈ S χ, V1e.Ve y h (ρ χ i)‖^2) +
          (∫ y in X..2*X, ‖∑ i ∈ S χ, V1e.Ve y h (ρ χ i)‖^2)) := by
      apply sum_le_sum
      intro χ _
      have hfL := V6b.V6e (S χ) (ρ χ) (X/2) h (by linarith) hh hhX
      have hfR := V6b.V6e (S χ) (ρ χ) X h hX hh (by linarith)
      rw [he] at hfL
      have hc := hfL.union_of_isClosed hfR isClosed_Icc isClosed_Icc
      rw [Set.Icc_union_Icc_eq_Icc (by linarith : X/2 ≤ X) (by linarith : X ≤ 2*X)] at hc
      exact PacketFixedZeroWindow.backward_smoothing_energy_le _ X δ hX hδ hδX hc
    _ ≤ A*(X/2) + A*X := by rw [sum_add_distrib]; exact add_le_add hAl hAr
    _ = _ := by ring

set_option maxHeartbeats 2500000 in
theorem integral_cover_energy_le (f : ℝ → ℝ) {M N b A : ℝ} (hM : 0 < M)
    (hMb : M ≤ b) (hbN : b ≤ N) (hA : 0 ≤ A)
    (hf : ∀ y, 0 ≤ f y) (hfInt : IntervalIntegrable f volume M (2*N))
    (hLocal : ∀ X ∈ Set.Icc M N, (∫ y in X..2*X, f y) ≤ A*X) :
    (∫ y in M..b, f y) ≤ 2*A*N := by
  let x (j : ℕ) := M*(2 : ℝ)^j
  have hMN := hMb.trans hbN
  have hN₀ : 0 < N := hM.trans_le hMN
  have hM2 : M ≤ 2*N := by linarith
  obtain ⟨k, hKlo, hKhi⟩ := exists_nat_pow_near ((one_le_div hM).2 hMN) (by norm_num : (1 : ℝ) < 2)
  have hxK : x k ≤ N := by
    dsimp only [x]
    rw [mul_comm]
    exact (le_div_iff₀ hM).1 hKlo
  have hxUp : N ≤ x (k+1) := by
    dsimp only [x]
    rw [mul_comm]
    exact (div_lt_iff₀ hM).1 hKhi |>.le
  have hxSucc (j : ℕ) : x (j+1) = 2*x j := by dsimp only [x]; rw [pow_succ]; ring
  have hxEnd : x (k+1) ≤ 2*N := by rw [hxSucc]; gcongr
  have hxMono : Monotone x := by
    intro i j hij
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hij) hM.le
  have hxStart : x 0 = M := by simp [x]
  have hStart (j : ℕ) : M ≤ x j := by rw [← hxStart]; exact hxMono (Nat.zero_le _)
  have hEnd (j : ℕ) (hj : j ≤ k+1) : x j ≤ 2*N := (hxMono hj).trans hxEnd
  have hInt {a b' : ℝ} (ha : M ≤ a) (hab : a ≤ b') (hb : b' ≤ 2*N) :
      IntervalIntegrable f volume a b' := by
    apply hfInt.mono_set
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le hM2]
    exact Set.Icc_subset_Icc ha hb
  have hMain (j : ℕ) (hj : j ≤ k+1) : (∫ y in M..x j, f y) ≤ A*(x j-M) := by
    induction j with
    | zero => simp [hxStart]
    | succ j ih =>
      have hj' : j ≤ k := by omega
      have hj'' : j ≤ k+1 := by omega
      have hjMono := hxMono (Nat.le_succ j)
      have hLocal' := hLocal (x j) ⟨hStart j, (hxMono hj').trans hxK⟩
      rw [← hxSucc] at hLocal'
      calc
        _ = (∫ y in M..x j, f y) + (∫ y in x j..x (j+1), f y) :=
          (intervalIntegral.integral_add_adjacent_intervals
            (hInt le_rfl (hStart j) (hEnd j hj'')) (hInt (hStart j) hjMono (hEnd (j+1) hj))).symm
        _ ≤ A*(x j-M) + A*x j := add_le_add (ih hj'') hLocal'
        _ = _ := by rw [hxSucc]; ring
  calc
    _ ≤ ∫ y in M..x (k+1), f y :=
      intervalIntegral.integral_mono_interval le_rfl hMb (hbN.trans hxUp)
        (Filter.Eventually.of_forall hf) (hInt le_rfl (hStart _) hxEnd)
    _ ≤ A*(x (k+1)-M) := hMain (k+1) le_rfl
    _ ≤ 2*A*N := by
      calc
        _ ≤ A*(2*N) := mul_le_mul_of_nonneg_left (by linarith only [hxEnd,hM]) hA
        _ = _ := by ring

set_option maxHeartbeats 2500000 in
private theorem zero_window_continuousOn {ι : Type*} (S : Finset ι) (ρ : ι → ℂ)
    (h : ℝ) (hh : 0 ≤ h) :
    ContinuousOn (fun y : ℝ => ∑ i ∈ S, V1e.Ve y h (ρ i)) (Set.Ioi 0) := by
  apply continuousOn_finsetSum
  intro i _
  have hpow : ContinuousOn (fun y : ℝ => (y : ℂ)^(ρ i)) (Set.Ioi 0) := by
    intro y hy
    exact (Complex.continuousAt_ofReal_cpow_const y (ρ i) (Or.inr (ne_of_gt hy))).continuousWithinAt
  have hShift : ContinuousOn (fun y : ℝ => ((y+h : ℝ) : ℂ)^(ρ i)) (Set.Ioi 0) := by
    apply hpow.comp (continuousOn_id.add continuousOn_const)
    intro y hy
    change 0 < y+h
    exact add_pos_of_pos_of_nonneg hy hh
  exact (hShift.sub hpow).div_const _

set_option maxHeartbeats 2500000 in
private theorem backward_average_continuousOn (f : ℝ → ℂ) {a b δ : ℝ}
    (hab : a ≤ b) (hδ : 0 ≤ δ)
    (hf : ContinuousOn f (Set.Icc (a-δ) b)) :
    ContinuousOn (V6i.V3q f δ) (Set.Icc a b) := by
  let primitive (y : ℝ) := ∫ x in a-δ..y, f x
  have hSmall : a-δ ≤ a := by linarith
  have hDomain := hSmall.trans hab
  have hInt : IntervalIntegrable f volume (a-δ) b := hf.intervalIntegrable_of_Icc hDomain
  have hP : ContinuousOn primitive (Set.Icc (a-δ) b) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hInt Set.left_mem_uIcc
    rw [Set.uIcc_of_le hDomain] at h
    exact h
  have hPt : ContinuousOn (fun y : ℝ => primitive (y-δ)) (Set.Icc a b) :=
    hP.comp (continuousOn_id.sub continuousOn_const) fun y hy =>
      ⟨sub_le_sub_right hy.1 δ, by linarith [hy.2]⟩
  have hPu := hP.mono (Set.Icc_subset_Icc hSmall le_rfl)
  have hConst : ContinuousOn (fun _ : ℝ => (δ : ℂ)⁻¹) (Set.Icc a b) := continuousOn_const
  apply (hConst.mul (hPu.sub hPt)).congr
  intro y hy
  have hi : a-δ ≤ y-δ := sub_le_sub_right hy.1 δ
  have hj : y-δ ≤ y := by linarith
  have hFirst := hInt.mono_set (by
    rw [Set.uIcc_of_le hi, Set.uIcc_of_le hDomain]
    exact Set.Icc_subset_Icc le_rfl (hj.trans hy.2))
  have hSecond := hInt.mono_set (by
    rw [Set.uIcc_of_le hj, Set.uIcc_of_le hDomain]
    exact Set.Icc_subset_Icc hi hy.2)
  have he := intervalIntegral.integral_add_adjacent_intervals hFirst hSecond
  change (δ : ℂ)⁻¹ * (∫ u in y-δ..y, f u) =
    (δ : ℂ)⁻¹ * ((∫ u in a-δ..y, f u) - (∫ u in a-δ..y-δ, f u))
  rw [← he, add_sub_cancel_left]

set_option maxHeartbeats 2500000 in
theorem smoothed_family_cover_energy_le {α ι : Type*} (F : Finset α) (S : α → Finset ι)
    (ρ : α → ι → ℂ) {M N b h δ A : ℝ} (hM : 0 < M) (hMb : M ≤ b) (hbN : b ≤ N)
    (hh : 0 ≤ h) (hhM : h ≤ M/2) (hδ : 0 < δ) (hδM : δ ≤ M/2) (hA : 0 ≤ A)
    (hE : ∀ Z ∈ Set.Icc (M/2) N,
      (∑ χ ∈ F, ∫ y in Z..2*Z, ‖∑ i ∈ S χ, V1e.Ve y h (ρ χ i)‖^2) ≤ A*Z) :
    (∑ χ ∈ F, ∫ y in M..b, ‖V6i.V3q (fun u => ∑ i ∈ S χ, V1e.Ve u h (ρ χ i)) δ y‖^2) ≤
      3*A*N := by
  let f (χ : α) (y : ℝ) :=
    ‖V6i.V3q (fun u => ∑ i ∈ S χ, V1e.Ve u h (ρ χ i)) δ y‖^2
  have hN : M ≤ N := hMb.trans hbN
  have hM2 : M ≤ 2*N := by linarith
  have hCont (χ : α) : ContinuousOn (f χ) (Set.Icc M (2*N)) :=
    ((backward_average_continuousOn _ hM2 hδ.le
      ((zero_window_continuousOn (S χ) (ρ χ) h hh).mono
        (fun y hy => by have h := hy.1; show 0 < y; linarith))).norm.pow 2)
  have hInt (χ : α) {x y : ℝ} (hxy : x ≤ y) (hx : M ≤ x) (hy : y ≤ 2*N) :
      IntervalIntegrable (f χ) volume x y :=
    ((hCont χ).mono (Set.Icc_subset_Icc hx hy)).intervalIntegrable_of_Icc hxy
  have hSCont : ContinuousOn (fun y => ∑ χ ∈ F, f χ y) (Set.Icc M (2*N)) :=
    continuousOn_finsetSum _ (fun χ _ => hCont χ)
  have hLocal (X : ℝ) (hX : X ∈ Set.Icc M N) :
      (∫ y in X..2*X, ∑ χ ∈ F, f χ y) ≤ ((3/2)*A)*X := by
    have hX₀ := hM.trans_le hX.1
    rw [intervalIntegral.integral_finsetSum (fun χ _ => hInt χ (by linarith) hX.1 (by linarith [hX.2]))]
    apply smoothed_family_energy_le F S ρ X h δ A hX₀ hh (by linarith [hX.1])
      hδ (by linarith [hX.1])
    intro Z hZ
    apply hE
    rcases (Set.mem_insert_iff.mp hZ) with rfl | hZ
    · exact ⟨by linarith [hX.1], by linarith [hX.2]⟩
    · have he := Set.mem_singleton_iff.mp hZ
      subst Z
      exact ⟨by linarith [hX.1], hX.2⟩
  have hB :=
    integral_cover_energy_le (fun y => ∑ χ ∈ F, f χ y) hM hMb hbN
      (show 0 ≤ (3/2)*A by positivity) (fun _ => sum_nonneg (fun _ _ => sq_nonneg _))
      (hSCont.intervalIntegrable_of_Icc hM2) hLocal
  rw [intervalIntegral.integral_finsetSum (fun χ _ => hInt χ hMb le_rfl (hbN.trans (by linarith)))] at hB
  exact hB.trans_eq (by ring)

end PacketFixedWindowMoment

end
end

section
section

open Filter Finset MeasureTheory OAI.Ostmann
open scoped BigOperators Interval Topology

namespace PacketFixedWindowMoment

set_option maxHeartbeats 2500000 in
theorem eventually_window_scale :
    ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 50 ≤ Real.log (n : ℝ) ∧ gap n ≤ 1/2 ∧
      (n : ℝ)^(-(1/5 : ℝ)) ≤ 1/(logScale n)^15 ∧
      (n : ℝ)^(-(7/40 : ℝ)) ≤ 1/(logScale n)^27 := by
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLog := (Real.tendsto_log_atTop.comp hNat).eventually_ge_atTop (50 : ℝ)
  have hGap := hNat.eventually eventually_gap_small
  have hLeft := hNat.eventually (eventually_power_saving 15 (by norm_num : (0 : ℝ) < 1/5))
  have hRight := hNat.eventually (eventually_power_saving 27 (by norm_num : (0 : ℝ) < 7/40))
  filter_upwards [eventually_ge_atTop (1 : ℕ), hLog, hGap, hLeft, hRight] with _ hn hl hg hs hh
  exact ⟨hn, hl, hg, hs, hh⟩

set_option maxHeartbeats 2500000 in
theorem harmonic_budget_le {n Q T : ℝ}
    (hn : 1 ≤ n) (hQ : 1 ≤ Q) (hQn : Q ≤ n) (hT : 1 ≤ T) (hUpper : T ≤ 64*n^3) :
    800 * Real.log (Q*T)^2 ≤ 39200 * (logScale n)^2 := by
  have hLog := log_ordinate_scale_le hn hQ hQn (zero_lt_one.trans_le hT) hUpper
  have hL : Real.log (Q*T) ≤ 7*logScale n := by linarith only [hLog]
  have hL₀ : 0 ≤ Real.log (Q*T) := Real.log_nonneg
    (one_le_mul_of_one_le_of_one_le hQ hT)
  calc
    _ ≤ 800 * (7 * logScale n)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL₀ hL 2) (by norm_num)
    _ = _ := by ring

set_option maxHeartbeats 2500000 in
theorem eventually_primitive_dyadic_energy :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop,
      ∀ Q : ℕ, 1 ≤ Q → Q ≤ n →
      ∀ F : Finset PrimitiveComplexCharacter, (∀ χ ∈ F, χ.modulus ≤ Q) →
      ∀ S : PrimitiveComplexCharacter → Finset ℕ,
        (∀ χ ∈ F, S χ ⊆ (V1 χ).V14 (8*(n : ℝ)^3)) →
        (∀ χ ∈ F, ∀ i ∈ S χ, |((V1 χ).zeros i).im| ≤ 2*(n : ℝ) →
          ((V1 χ).zeros i).re ≤ 1-gap n) →
        ∀ {X h : ℝ}, 1 < X → X ≤ n → (n : ℝ)^(99/100 : ℝ)/2 ≤ X →
          (n : ℝ)^(7/20 : ℝ) ≤ h → (n : ℝ)^(1/5 : ℝ)*(Q : ℝ)^2 ≤ h → h ≤ X →
          (∑ χ ∈ F, ∫ y in X..2*X,
            ‖∑ i ∈ S χ, V1e.Ve y h ((V1 χ).zeros i)‖^2) ≤ A*h^2*X/(logScale n)^10 := by
  classical
  obtain ⟨C, hC, hCapped⟩ := PacketFixedWindowCount.primitive_capped_count
  let J := 64 / Real.log (14/13)
  let D := max (21*J) (C*3*7^13)
  have hJ : 0 < J := div_pos (by norm_num) (Real.log_pos (by norm_num))
  have hD : 0 < D := (mul_pos (by norm_num) hJ).trans_le (le_max_left _ _)
  have hWin : 0 < windowConstant D := by
    have hL₂ : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have := momentConstant_nonneg
    unfold windowConstant
    positivity
  refine ⟨windowConstant D, hWin, ?_⟩
  filter_upwards [eventually_window_scale] with n hnData
  obtain ⟨hn, hLog, hGap, hLeft, hRight⟩ := hnData
  intro Q hQ hQn F hF S hS hEx X h hX hXn hXlo hh₁ hh₂ hhX
  let K := 3 * Nat.log 2 n + 5
  let U := 8 * (n : ℝ)^3
  let ρ (χ : PrimitiveComplexCharacter) := (V1 χ).zeros
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hQR : 1 ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hQnR : (Q : ℝ) ≤ n := by exact_mod_cast hQn
  have hX₀ : 0 < X := zero_lt_one.trans hX
  have hh₀ : 0 < h := (Real.rpow_pos_of_pos (zero_lt_one.trans_le hnR) _).trans_le hh₁
  have hu : 2 ≤ U := by dsimp only [U]; nlinarith only [one_le_pow₀ hnR (n := 3)]
  have hU64 : U ≤ 64*(n : ℝ)^3 := by dsimp only [U]; gcongr; norm_num
  have hKU : U ≤ (2 : ℝ)^(K+1) ∧ (2 : ℝ)^(K+1) ≤ 64*(n : ℝ)^3 := cutoff_dyadic_bounds n hn
  have hCap (χ : PrimitiveComplexCharacter) (hχ : χ ∈ F) (i : ℕ) (hi : i ∈ S χ) :
      |(ρ χ i).im| ≤ (2 : ℝ)^(K+1) :=
    (((V1 χ).V2r U i).1 (hS χ hχ hi)).trans hKU.1
  have hRow (χ : PrimitiveComplexCharacter) (hχ : χ ∈ F) (i : ℕ) (hi : i ∈ S χ) :
      (∑ j ∈ S χ, 1 / (1 + |(ρ χ i).im - (ρ χ j).im|)) ≤ 39200*(logScale n)^2 :=
    (PacketFixedWindow.primitive_harmonic_row_all Q hQ U hu χ (hF χ hχ) (S χ) (hS χ hχ) i hi).trans
      (harmonic_budget_le hnR hQR hQnR ((by norm_num : (1 : ℝ) ≤ 2).trans hu) hU64)
  let bin (k : ℕ) (χ : PrimitiveComplexCharacter) :=
    V6b.Vpt (S χ) (fun i => (ρ χ i).im) k
  have hOne (k : ℕ) : 1 ≤ (2 : ℝ)^k := one_le_pow₀ (by norm_num)
  have hDouble (k : ℕ) (hk : k ∈ range (K+1)) : 2*(2 : ℝ)^k ≤ 64*(n : ℝ)^3 := by
    rw [mul_comm, ← pow_succ]
    exact (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt (mem_range.mp hk))).trans hKU.2
  have hHeight (k : ℕ) (χ : PrimitiveComplexCharacter) : bin k χ ⊆ (V1 χ).V14 (2*(2 : ℝ)^k) := by
    intro i hi
    apply ((V1 χ).V2r _ _).2
    simpa only [pow_succ, mul_comm] using (mem_filter.mp hi).2.1
  have hLogK (k : ℕ) (hk : k ∈ range (K+1)) :
      1 + Real.log ((Q : ℝ)*(2*(2 : ℝ)^k)) ≤ 7*logScale n :=
    log_ordinate_scale_le hnR hQR hQnR (by positivity) (hDouble k hk)
  have hTotal (k : ℕ) (hk : k ∈ range (K+1)) :
      (∑ χ ∈ F, ((bin k χ).card : ℝ)) ≤ D*logScale n*((Q : ℝ)^2*(2 : ℝ)^k) := by
    let T := (2 : ℝ)^k
    have hT : 1 ≤ T := hOne k
    have hTC := PacketFixedWindowCount.primitive_total_count Q hQ (2*T) (by linarith)
      F hF (bin k) (fun χ _ => hHeight k χ)
    calc
      _ ≤ J * (Q : ℝ)^2 * (2*T+1) * Real.log ((Q : ℝ)*(2*T)) := hTC
      _ ≤ (21*J)*logScale n*((Q : ℝ)^2*T) :=
        PacketFixedWindowCount.primitive_total_dyadic_le Q T n J hQR hT hJ.le (hLogK k hk)
      _ ≤ _ := by
        have hL : 0 ≤ logScale n := by unfold logScale; linarith only [hLog]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hL) (by positivity)
  have hDensity (k : ℕ) (hk : k ∈ range (K+1)) (b : ℝ) (hb : b ∈ Set.Icc 0 (1/2 : ℝ)) :
      (∑ χ ∈ F, (((bin k χ).filter (fun i => 1-b ≤ (ρ χ i).re)).card : ℝ)) ≤
        D*(logScale n)^13*((Q : ℝ)^2*(2 : ℝ)^k)^((12/5 + 1/1000 : ℝ)*b) := by
    let T := (2 : ℝ)^k
    let above (χ : PrimitiveComplexCharacter) := (bin k χ).filter (fun i => 1-b ≤ (ρ χ i).re)
    have hCb := hCapped Q hQ (σ := 1-b) (T := 2*T)
      (by linarith only [hOne k]) (by linarith only [hb.2]) (by linarith only [hb.1])
      F hF above
      (fun χ _ => (filter_subset _ _).trans (hHeight k χ))
      (fun χ _ i hi => (mem_filter.mp hi).2)
    rw [show (1 : ℝ)-(1-b) = b by ring] at hCb
    calc
      _ ≤ C*((Q : ℝ)^2*(2*T+1))^(min 1 ((12/5+1/1000)*b)) *
          (1+Real.log ((Q : ℝ)*(2*T)))^13 := hCb
      _ ≤ (C*3*7^13)*(logScale n)^13*((Q : ℝ)^2*T)^((12/5+1/1000)*b) :=
        PacketFixedWindowCount.primitive_capped_dyadic_le Q T n C (12/5+1/1000) b
          hQR (hOne k) (zero_le_one.trans hC) (by norm_num) hb.1 (hLogK k hk)
      _ ≤ _ := by
        have hL : 0 ≤ logScale n := by unfold logScale; linarith only [hLog]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hL _)) (by positivity)
  exact dyadic_energy_le F S ρ K (n := (n : ℝ)) (Q := (Q : ℝ))
    (a := 4/5) (c := 12/5+1/1000) hnR hX hXn hXlo hQR hhX hh₁ hh₂
    (PacketFixedWindowGeometry.density_base_le hnR hXn hh₀ hh₂)
    (by norm_num) (by norm_num) (by norm_num) hD.le hLog hGap hLeft hRight hKU.2
    (fun χ _ i _ => let p := (V1 χ).in_strip i; ⟨p.1, p.2.le⟩)
    hCap hEx hRow hTotal hDensity

set_option maxHeartbeats 2500000 in
theorem eventually_primitive_smoothed_cover :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop,
      ∀ Q : ℕ, 1 ≤ Q → Q ≤ n →
      ∀ F : Finset PrimitiveComplexCharacter, (∀ χ ∈ F, χ.modulus ≤ Q) →
      ∀ S : PrimitiveComplexCharacter → Finset ℕ,
        (∀ χ ∈ F, S χ ⊆ (V1 χ).V14 (8*(n : ℝ)^3)) →
        (∀ χ ∈ F, ∀ i ∈ S χ, |((V1 χ).zeros i).im| ≤ 2*(n : ℝ) →
          ((V1 χ).zeros i).re ≤ 1-gap n) →
        ∀ {M b h δ : ℝ}, 2 < M → (n : ℝ)^(99/100 : ℝ) ≤ M → M ≤ b → b ≤ n →
          (n : ℝ)^(7/20 : ℝ) ≤ h → (n : ℝ)^(1/5 : ℝ)*(Q : ℝ)^2 ≤ h →
          h ≤ M/2 → 0 < δ → δ ≤ M/2 →
          (∑ χ ∈ F, ∫ y in M..b, ‖V6i.V3q
            (fun u => ∑ i ∈ S χ, V1e.Ve u h ((V1 χ).zeros i)) δ y‖^2) ≤
            A*h^2*n/(logScale n)^10 := by
  obtain ⟨A, hA, hEvent⟩ := eventually_primitive_dyadic_energy
  refine ⟨3*A, by positivity, ?_⟩
  filter_upwards [hEvent, eventually_ge_atTop (1 : ℕ)] with n hMain hn
  intro Q hQ hQn F hF S hS hEx M b h δ hM hMlo hMb hbN hh₁ hh₂ hhM hδ hδM
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hh : 0 ≤ h := (Real.rpow_nonneg (zero_le_one.trans hnR) _).trans hh₁
  have hL : 0 ≤ logScale n := by unfold logScale; exact add_nonneg zero_le_one (Real.log_nonneg hnR)
  have hBound := smoothed_family_cover_energy_le F S (fun χ => (V1 χ).zeros)
    (show 0 < M by linarith) hMb hbN hh hhM hδ hδM
    (A := A*h^2/(logScale n)^10) (by positivity)
    (fun X hX => by
      have h := hMain Q hQ hQn F hF S hS hEx
        (show 1 < X by linarith only [hM,hX.1]) hX.2 (by linarith only [hMlo,hX.1]) hh₁ hh₂ (hhM.trans hX.1)
      exact h.trans_eq (by ring))
  exact hBound.trans_eq (by ring)

end PacketFixedWindowMoment

end
end

section
section

open Finset OAI.Ostmann
open scoped BigOperators Classical

namespace PacketFixedWindowCount

open PacketWidePrimitiveDensity (CharacterTag nonprincipalFamily)

set_option maxHeartbeats 2500000 in
noncomputable def primitiveCharacterFamily (P : ℕ) : Finset PrimitiveComplexCharacter :=
  (nonprincipalFamily P).attach.map (tagEmbedding P)

set_option maxHeartbeats 2500000 in
theorem mem_primitiveCharacterFamily {P : ℕ} {χ : PrimitiveComplexCharacter} :
    χ ∈ primitiveCharacterFamily P ↔ χ.modulus ≤ P := by
  constructor
  · intro h
    obtain ⟨i, _, rfl⟩ := mem_map.mp h
    change i.val.1.val + 1 ≤ P
    exact i.val.1.isLt
  · exact mem_tagged_chars χ

set_option maxHeartbeats 2500000 in
theorem sum_primitiveCharacterFamily {E : Type*} [AddCommMonoid E] (P : ℕ)
    (g : (r : ℕ) → DirichletCharacter ℂ r → E) :
    (∑ χ ∈ primitiveCharacterFamily P, g χ.modulus χ.character) =
      ∑ r ∈ Icc 1 P, ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter
        (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1), g r ψ := by
  have hSigma : nonprincipalFamily P =
      (univ : Finset (Fin P)).sigma (fun i =>
        (univ : Finset (DirichletCharacter ℂ (i.val+1))).filter (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1)) := by
    ext ⟨i, ψ⟩
    simp [nonprincipalFamily]
  calc
    _ = ∑ i ∈ nonprincipalFamily P, g (i.1.val+1) i.2 := by
      rw [primitiveCharacterFamily, sum_map, ← sum_attach (nonprincipalFamily P)
        (fun i : CharacterTag P => g (i.1.val+1) i.2)]
      rfl
    _ = ∑ i : Fin P, ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (i.val+1))).filter
        (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1), g (i.val+1) ψ := by rw [hSigma, sum_sigma]
    _ = _ := by
      apply sum_bij (fun i _ => i.val+1)
      · intro i _
        exact mem_Icc.mpr ⟨Nat.succ_pos _, i.isLt⟩
      · intro i _ j _ h
        exact Fin.ext (Nat.add_right_cancel h)
      · intro r hr
        have h := mem_Icc.mp hr
        exact ⟨⟨r-1, by omega⟩, mem_univ _, by simp; omega⟩
      · intro i _
        exact sum_congr (by ext ψ; simp) (fun _ _ => rfl)

set_option maxHeartbeats 2500000 in
theorem sum_primitive_by_principal {E : Type*} [AddCommMonoid E] {P : ℕ} (hP : 1 ≤ P)
    (g : (r : ℕ) → DirichletCharacter ℂ r → E) :
    (∑ r ∈ Icc 1 P, ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive), g r ψ) =
      g 1 1 + ∑ χ ∈ primitiveCharacterFamily P, g χ.modulus χ.character := by
  have hPoint (r : ℕ) (hr : r ∈ Icc 1 P) :
      (∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive), g r ψ) =
        (if r = 1 then g 1 1 else 0) +
          ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter
            (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1), g r ψ := by
    by_cases h : r = 1
    · subst r
      have hFull : (univ : Finset (DirichletCharacter ℂ 1)).filter
          (fun ψ => ψ.IsPrimitive) = {1} := by
        ext ψ
        rw [DirichletCharacter.level_one ψ, mem_filter, mem_singleton]
        exact ⟨fun _ => rfl, fun _ => ⟨mem_univ _, DirichletCharacter.isPrimitive_one_level_one⟩⟩
      rw [hFull, sum_singleton, if_pos rfl]
      calc
        g 1 1 = g 1 1 + 0 := (add_zero _).symm
        _ = _ := by
          congr 1
          symm
          apply sum_eq_zero
          intro ψ hψ
          exfalso
          simpa [Finset.mem_filter, DirichletCharacter.level_one ψ] using hψ
    · haveI : NeZero r := ⟨(show 0 < r from (mem_Icc.mp hr).1).ne'⟩
      have hEquiv : (univ : Finset (DirichletCharacter ℂ r)).filter
          (fun ψ => ψ.IsPrimitive) =
          univ.filter (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1) := by
        ext ψ
        simp only [mem_filter, mem_univ, true_and]
        refine ⟨fun hPrim => ⟨hPrim, ?_⟩, And.left⟩
        intro he
        subst ψ
        exact h ((DirichletCharacter.isPrimitive_def _).mp hPrim |>.symm.trans
          (DirichletCharacter.conductor_one (R := ℂ)))
      simp [h,hEquiv]
  simp_rw [sum_primitiveCharacterFamily]
  calc
    _ = ∑ r ∈ Icc 1 P, ((if r = 1 then g 1 1 else 0) +
        ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter
          (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1), g r ψ) := sum_congr rfl hPoint
    _ = _ := by
      rw [sum_add_distrib]
      have hOne : 1 ∈ Icc 1 P := mem_Icc.mpr ⟨le_rfl,hP⟩
      simp [hOne]

end PacketFixedWindowCount

end
end

section
section

open Filter Finset MeasureTheory
open Goldbach (regularizedL)
open scoped BigOperators Classical Interval Topology

namespace PacketFixedWindowCount

open PacketFixedWindowMoment (gap)

set_option maxHeartbeats 2500000 in
theorem eventually_zeta_window_excluded :
    ∀ᶠ n : ℕ in atTop, ∀ i ∈ Vx.V3b (8 * (n : ℝ)^3),
      |i.val.1.im| ≤ 2 * (n : ℝ) → i.val.1.re ≤ 1 - gap (n : ℝ) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    PacketLargeSieveSmallOdd.eventually_noSmallNearZeros 0] with n hn hNo i _ hi
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hCap : 1 ≤ PacketLargeSieveSmallOdd.denominatorCap n := by
    unfold PacketLargeSieveSmallOdd.denominatorCap
    apply Nat.le_floor
    simpa only [Nat.cast_one] using
      (Real.one_le_rpow hn₁ (by norm_num : (0 : ℝ) ≤ 3 / 10))
  have hOdd : 1 / 2^((1 : ℕ).factorization 2) ≤ (Nat.log 2 (n + 2))^0 := by simp
  by_contra h
  have hNear : 1 - PacketLargeSieveSmallOdd.realGap n < i.val.1.re :=
    lt_of_not_ge h
  exact (hNo 1 hCap hOdd (1 : DirichletCharacter ℂ 1)
    DirichletCharacter.isPrimitive_one_level_one i.val.1 hi hNear)
      (regularized_zeta_zero i.property.1)

end PacketFixedWindowCount

namespace PacketFixedWindowMoment

open PacketFixedWindowCount

noncomputable section

/- The dyadic window energy for the principal zero-copy family. -/
set_option maxHeartbeats 2500000 in
theorem zeta_dyadic_energy_le :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, 1 ≤ n → ∀ {X h : ℝ},
      1 < X → X ≤ (n : ℝ) → (n : ℝ)^(99 / 100 : ℝ) / 2 ≤ X →
      h ≤ X → (n : ℝ)^(7 / 20 : ℝ) ≤ h →
      50 ≤ Real.log (n : ℝ) → gap (n : ℝ) ≤ 1 / 2 →
      (n : ℝ)^(-(1 / 5 : ℝ)) ≤ 1 / (logScale (n : ℝ))^15 →
      (n : ℝ)^(-(7 / 40 : ℝ)) ≤ 1 / (logScale (n : ℝ))^27 →
      (∀ i ∈ Vx.V3b (8 * (n : ℝ)^3),
        |i.val.1.im| ≤ 2 * (n : ℝ) → i.val.1.re ≤ 1 - gap (n : ℝ)) →
      (∫ y in X..2 * X, ‖∑ i ∈ Vx.V3b (8 * (n : ℝ)^3), V1e.Ve y h i.val.1‖^2) ≤
        A * h^2 * X / (logScale (n : ℝ))^10 := by
  obtain ⟨C, hC, hDensity⟩ := zeta_capped_count
  let D : ℝ := 140 + C * 3 * 7^13
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨windowConstant D, windowConstant_nonneg hD, ?_⟩
  intro n hn X h hX hXhi hXlo hhX hh₁ hLog hGapSmall hLeftSaving hHighSaving hExclude
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans_le hn₁
  have hh₀ : 0 < h := (Real.rpow_pos_of_pos hn₀ _).trans_le hh₁
  have hh₂ : (n : ℝ)^(1 / 5 : ℝ) * (1 : ℝ)^2 ≤ h := by
    simp only [one_pow, mul_one]
    exact (Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num : (1 / 5 : ℝ) ≤ 7 / 20)).trans hh₁
  have hScale : (1 : ℝ)^2 * X / h ≤ (n : ℝ)^(13 / 20 : ℝ) := by
    simp only [one_pow, one_mul]
    apply (div_le_iff₀ hh₀).mpr
    calc
      _ ≤ (n : ℝ) := hXhi
      _ = (n : ℝ)^(13 / 20 : ℝ) * (n : ℝ)^(7 / 20 : ℝ) := by
        rw [← Real.rpow_add hn₀]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hh₁ (Real.rpow_nonneg hn₀.le _)
  let K := 3 * Nat.log 2 n + 5
  let U := 8 * (n : ℝ)^3
  let Z := Vx.V3b U
  let γ (i : Vx.V1o) := i.val.1.im
  have hCut : U ≤ (2 : ℝ)^(K + 1) ∧ (2 : ℝ)^(K + 1) ≤ 64 * (n : ℝ)^3 :=
    cutoff_dyadic_bounds n hn
  have hU₂ : 2 ≤ U := by
    have hnCube : (1 : ℝ) ≤ (n : ℝ)^3 := one_le_pow₀ hn₁
    dsimp only [U]
    linarith
  have hU₀ : 0 < U := by linarith
  have hULog : 1 + Real.log U ≤ 7 * logScale (n : ℝ) := by
    simpa only [one_mul] using
      (log_ordinate_scale_le (Q := 1) hn₁ le_rfl hn₁ hU₀ (hCut.1.trans hCut.2))
  have hLogU₀ : 0 ≤ Real.log U := Real.log_nonneg (by linarith)
  have hRow (i : Vx.V1o) (hi : i ∈ Z) :
      (∑ j ∈ Z, 1 / (1 + |i.val.1.im - j.val.1.im|)) ≤ 39200 * (logScale (n : ℝ))^2 := by
    calc
      _ ≤ 800 * (Real.log U)^2 := PacketFixedWindow.zeta_harmonic_row_all U hU₂ Z (fun _ hi => hi) i hi
      _ ≤ 800 * (7 * logScale (n : ℝ))^2 := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact pow_le_pow_left₀ hLogU₀ (by linarith only [hULog]) 2
      _ = _ := by ring
  have hBox (k : ℕ) (hk : k ∈ range (K + 1)) :
      let t := (2 : ℝ)^k
      1 ≤ t ∧ V6b.Vpt Z γ k ⊆ Vx.V3b (2 * t) ∧
        1 + Real.log (2 * t) ≤ 7 * logScale (n : ℝ) := by
    dsimp only
    have hT : (1 : ℝ) ≤ (2 : ℝ)^k := one_le_pow₀ (by norm_num)
    have hkp : k < K + 1 := mem_range.mp hk
    have htCap : (2 : ℝ)^(k + 1) ≤ (2 : ℝ)^(K + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have htMax : 2 * (2 : ℝ)^k ≤ 64 * (n : ℝ)^3 := by
      simpa only [pow_succ, mul_comm (2 : ℝ)] using htCap.trans hCut.2
    refine ⟨hT, ?_, ?_⟩
    · intro i hi
      have him : |i.val.1.im| ≤ (2 : ℝ)^(k + 1) := (mem_filter.mp hi).2.1
      exact (Vx.V5l _ i).mpr (by simpa only [pow_succ, mul_comm (2 : ℝ)] using him)
    · simpa only [one_mul] using (log_ordinate_scale_le (Q := 1) hn₁ le_rfl hn₁
        (show 0 < 2 * (2 : ℝ)^k by linarith only [hT]) htMax)
  have hTotal (k : ℕ) (hk : k ∈ range (K + 1)) :
      ((V6b.Vpt Z γ k).card : ℝ) ≤ D * logScale (n : ℝ) * (2 : ℝ)^k := by
    obtain ⟨hT, hSub, hBoxLog⟩ := hBox k hk
    let t := (2 : ℝ)^k
    have hT₂ : 2 ≤ 2 * t := by linarith only [hT]
    have hRaw := zeta_total_count (2 * t) hT₂ (V6b.Vpt Z γ k) hSub
    have hNorm := zeta_total_dyadic_le t (n : ℝ) 10 hT (by norm_num) hBoxLog
    have hCoeff : (14 : ℝ) * 10 ≤ D := by
      dsimp only [D]
      have hNonnegative : 0 ≤ C * 3 * 7^13 := by positivity
      linarith
    have hLs : 0 ≤ logScale (n : ℝ) := by unfold logScale; linarith only [hLog]
    calc
      _ ≤ 10 * (2 * t) * Real.log (2 * t) := hRaw
      _ ≤ (14 * 10) * (1 + Real.log (n : ℝ)) * t := hNorm
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoeff hLs)
        (zero_le_one.trans hT)
  have hCount (k : ℕ) (hk : k ∈ range (K + 1)) (b : ℝ) (hb : b ∈ Set.Icc 0 (1 / 2 : ℝ)) :
      (((V6b.Vpt Z γ k).filter (fun i => 1 - b ≤ i.val.1.re)).card : ℝ) ≤
        D * (logScale (n : ℝ))^13 * ((2 : ℝ)^k)^(3 * b) := by
    obtain ⟨hT, hSub, hBoxLog⟩ := hBox k hk
    let t := (2 : ℝ)^k
    let I := (V6b.Vpt Z γ k).filter (fun i => 1 - b ≤ i.val.1.re)
    have hT₂ : 2 ≤ 2 * t := by linarith only [hT]
    have hRaw := hDensity (σ := 1 - b) (T := 2 * t) hT₂
      (by linarith only [hb.2]) (by linarith only [hb.1]) I
      ((filter_subset _ _).trans hSub) (fun i hi => (mem_filter.mp hi).2)
    rw [show 1 - (1 - b) = b by ring] at hRaw
    have hNorm := zeta_capped_dyadic_le t (n : ℝ) C b hT hC.le hb.1 hBoxLog
    have hCoeff : C * 3 * 7^13 ≤ D := le_add_of_nonneg_left (by norm_num)
    have hLs : 0 ≤ logScale (n : ℝ) := by unfold logScale; linarith only [hLog]
    calc
      _ ≤ C * (2 * t)^(min 1 (3 * b)) * (Real.log (2 * t))^13 := hRaw
      _ ≤ C * 3 * 7^13 * (1 + Real.log (n : ℝ))^13 * t^(3 * b) := hNorm
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoeff (pow_nonneg hLs _))
        (Real.rpow_nonneg (zero_le_one.trans hT) _)
  have h := dyadic_energy_le ({()} : Finset Unit) (fun _ => Z) (fun _ i => i.val.1) K
    hn₁ hX hXhi hXlo (by norm_num : (1 : ℝ) ≤ 1) hhX hh₁ hh₂ hScale
    (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) ≤ 3)
    (by norm_num : (3 : ℝ) * (13 / 20 : ℝ) ≤ 39 / 20) hD
    hLog hGapSmall hLeftSaving hHighSaving hCut.2
    (fun _ _ i _ => ⟨i.property.1.1, i.property.1.2.1.le⟩)
    (fun _ _ i hi => ((Vx.V5l U i).mp hi).trans hCut.1)
    (fun _ _ i hi him => hExclude i hi him)
    (fun _ _ i hi => hRow i hi)
    (fun k hk => by simpa only [sum_singleton, one_pow, one_mul] using hTotal k hk)
    (fun k hk b hb => by simpa only [sum_singleton, one_pow, one_mul] using hCount k hk b hb)
  simpa only [sum_singleton] using h

set_option maxHeartbeats 2500000 in
theorem eventually_zeta_smoothed_cover :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop, ∀ {M b h δ : ℝ},
      (n : ℝ)^(99 / 100 : ℝ) ≤ M → M ≤ b → b ≤ (n : ℝ) →
      (n : ℝ)^(7 / 20 : ℝ) ≤ h → h ≤ M / 2 → 0 < δ → δ ≤ M / 2 →
      (∫ y in M..b, ‖V6i.V3q (fun u =>
        ∑ i ∈ Vx.V3b (8 * (n : ℝ)^3), V1e.Ve u h i.val.1) δ y‖^2) ≤
        A * h^2 * (n : ℝ) / (logScale (n : ℝ))^10 := by
  obtain ⟨C, hC, hEnergy⟩ := zeta_dyadic_energy_le
  refine ⟨3 * C, by positivity, ?_⟩
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hPower :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 99 / 100)).comp hNat
  have hLog := Real.tendsto_log_atTop.comp hNat
  filter_upwards [eventually_ge_atTop (1 : ℕ), hPower.eventually_ge_atTop 4,
      hLog.eventually_ge_atTop 50, hNat.eventually eventually_gap_small,
      hNat.eventually (eventually_power_saving 15
        (by norm_num : (0 : ℝ) < 1 / 5)),
      hNat.eventually (eventually_power_saving 27
        (by norm_num : (0 : ℝ) < 7 / 40)),
      eventually_zeta_window_excluded] with n hn hPowerN hLogN hGap hLeft hHigh hExclude
  intro M b h δ hMlo hMb hbN hh₁ hhM hδ hδM
  change (4 : ℝ) ≤ (n : ℝ)^(99 / 100 : ℝ) at hPowerN
  change (50 : ℝ) ≤ Real.log (n : ℝ) at hLogN
  let Z := Vx.V3b (8 * (n : ℝ)^3)
  let A₀ := C * h^2 / (logScale (n : ℝ))^10
  have hM₀ : 0 < M := by linarith only [hPowerN, hMlo]
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hh₀ : 0 ≤ h := ((Real.rpow_pos_of_pos hn₀ _).trans_le hh₁).le
  have hLogScale : 0 < logScale (n : ℝ) := by unfold logScale; linarith only [hLogN]
  have hA₀ : 0 ≤ A₀ := by dsimp only [A₀]; positivity
  have hLocal (X : ℝ) (hX : X ∈ Set.Icc (M / 2) (n : ℝ)) :
      (∫ y in X..2 * X, ‖∑ i ∈ Z, V1e.Ve y h i.val.1‖^2) ≤ A₀ * X := by
    have hXlo : (n : ℝ)^(99 / 100 : ℝ) / 2 ≤ X :=
      (div_le_div_of_nonneg_right hMlo (by norm_num)).trans hX.1
    have hXgt : 1 < X := by linarith only [hPowerN, hXlo]
    have hE := hEnergy n hn hXgt hX.2 hXlo (hhM.trans hX.1) hh₁
      hLogN hGap hLeft hHigh hExclude
    exact hE.trans_eq (by dsimp only [A₀]; ring)
  have hCover := smoothed_family_cover_energy_le ({()} : Finset Unit) (fun _ => Z)
    (fun _ i => i.val.1) hM₀ hMb hbN hh₀ hhM hδ hδM hA₀
    (fun X hX => by simpa only [sum_singleton] using hLocal X hX)
  simpa only [sum_singleton] using hCover.trans_eq (by dsimp only [A₀]; ring)

end

end PacketFixedWindowMoment

end
end

section
section

open Finset
open scoped BigOperators

namespace PacketShiftedRieszGrid

set_option maxHeartbeats 2500000 in
private noncomputable def gridCharacter (q : ℕ) [NeZero q] (a : ZMod q) (k : ℤ) : ℂ :=
  ZMod.stdAddChar (a * (k : ZMod q))

set_option maxHeartbeats 2500000 in
private theorem gridCharacter_zero (q : ℕ) [NeZero q] (a : ZMod q) :
    gridCharacter q a 0 = 1 := by
  simp [gridCharacter, AddChar.map_zero_eq_one]

set_option maxHeartbeats 2500000 in
private theorem gridCharacter_add (q : ℕ) [NeZero q] (a : ZMod q) (j k : ℤ) :
    gridCharacter q a (j + k) = gridCharacter q a j * gridCharacter q a k := by
  simp only [gridCharacter, Int.cast_add, mul_add, AddChar.map_add_eq_mul]

set_option maxHeartbeats 2500000 in
private theorem gridCharacter_sum_zero (q : ℕ) [NeZero q] (k : ℤ)
    (hnz : (k : ZMod q) ≠ 0) :
    (∑ a : ZMod q, gridCharacter q a k) = 0 := by
  simpa [gridCharacter, hnz] using
    AddChar.sum_mulShift (k : ZMod q) (ZMod.isPrimitive_stdAddChar q)

set_option maxHeartbeats 2500000 in
private noncomputable def gridSum (q : ℕ) [NeZero q] (stride : ℤ)
    (positive negative : ℕ → ℂ) (m : ℕ) (k : ℤ) : ℂ :=
  ∑ a : ZMod q, gridCharacter q a (stride * k) *
    ∏ j ∈ range m, (1 + (positive j * gridCharacter q a (stride * ((2 : ℤ) ^ j)) +
      negative j * gridCharacter q a (stride * (-((2 : ℤ) ^ j)))))

set_option maxHeartbeats 2500000 in
private theorem gridSum_succ (q : ℕ) [NeZero q] (stride : ℤ)
    (positive negative : ℕ → ℂ) (m : ℕ) (k : ℤ) :
    gridSum q stride positive negative (m + 1) k =
      gridSum q stride positive negative m k +
        positive m * gridSum q stride positive negative m (k + (2 : ℤ) ^ m) +
        negative m * gridSum q stride positive negative m (k - (2 : ℤ) ^ m) := by
  simp only [gridSum, prod_range_succ, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  simp only [sub_eq_add_neg, mul_add, gridCharacter_add]
  ring

set_option maxHeartbeats 2500000 in
private theorem gridSum_zero (q : ℕ) [NeZero q] (stride : ℤ) (positive negative : ℕ → ℂ) (bound : ℤ)
    (hmode : ∀ k : ℤ, k ≠ 0 → |k| < bound → ((stride * k : ℤ) : ZMod q) ≠ 0) :
    ∀ (m : ℕ) (k : ℤ), (2 : ℤ) ^ m ≤ |k| →
      |k| + (2 : ℤ) ^ m - 1 < bound → gridSum q stride positive negative m k = 0 := by
  intro m
  induction m with
  | zero =>
    intro k hsize hq
    simp only [pow_zero] at hsize hq
    have hk : k ≠ 0 := by
      intro hz
      rw [hz, abs_zero] at hsize
      omega
    simpa [gridSum] using gridCharacter_sum_zero q (stride * k) (hmode k hk (by omega))
  | succ m ih =>
    intro k hsize hq
    let r : ℤ := 2 ^ m
    have hr : 0 < r := pow_pos (by decide : (0 : ℤ) < 2) m
    have hstep : (2 : ℤ) ^ (m + 1) = 2 * r := by
      simp [r, pow_succ, mul_comm]
    rw [hstep] at hsize hq
    have hlu : |k| ≤ |k + r| + r := by
      simpa only [add_neg_cancel_right, abs_neg, abs_of_pos hr] using abs_add_le (k + r) (-r)
    have hll : |k| ≤ |k - r| + r := by
      simpa only [sub_add_cancel, abs_of_pos hr] using abs_add_le (k - r) r
    have huu : |k + r| ≤ |k| + r := by
      simpa only [abs_of_pos hr] using abs_add_le k r
    have hul : |k - r| ≤ |k| + r := by
      simpa only [sub_eq_add_neg, abs_neg, abs_of_pos hr] using abs_add_le k (-r)
    have hmid : gridSum q stride positive negative m k = 0 := ih k (by change r ≤ |k|; omega)
      (by change |k| + r - 1 < bound; omega)
    have hupper : gridSum q stride positive negative m (k + r) = 0 := ih (k + r)
      (by change r ≤ |k + r|; omega) (by change |k + r| + r - 1 < bound; omega)
    have hlower : gridSum q stride positive negative m (k - r) = 0 := ih (k - r)
      (by change r ≤ |k - r|; omega) (by change |k - r| + r - 1 < bound; omega)
    rw [gridSum_succ]
    change gridSum q stride positive negative m k +
      positive m * gridSum q stride positive negative m (k + r) +
      negative m * gridSum q stride positive negative m (k - r) = 0
    simp [hmid, hupper, hlower]

set_option maxHeartbeats 2500000 in
private theorem character_product_sum_of_frequency_gap (q : ℕ) [NeZero q]
    (stride : ℤ) (positive negative : ℕ → ℂ) (m : ℕ) (bound : ℤ)
    (hmode : ∀ k : ℤ, k ≠ 0 → |k| < bound → ((stride * k : ℤ) : ZMod q) ≠ 0)
    (hq : (2 : ℤ) ^ m - 1 < bound) :
    (∑ a : ZMod q, ∏ j ∈ range m,
      (1 + (positive j * gridCharacter q a (stride * ((2 : ℤ) ^ j)) +
        negative j * gridCharacter q a (stride * (-((2 : ℤ) ^ j)))))) = (q : ℂ) := by
  suffices h : gridSum q stride positive negative m 0 = (q : ℂ) by
    rw [gridSum] at h
    simp only [mul_zero, gridCharacter_zero, one_mul] at h
    exact h
  induction m with
  | zero =>
    simp [gridSum, gridCharacter_zero, ZMod.card]
  | succ m ih =>
    let r : ℤ := 2 ^ m
    have hr : 0 < r := pow_pos (by decide : (0 : ℤ) < 2) m
    have hstep : (2 : ℤ) ^ (m + 1) = 2 * r := by
      simp [r, pow_succ, mul_comm]
    rw [hstep] at hq
    have hprev : (2 : ℤ) ^ m - 1 < bound := by
      change r - 1 < bound
      omega
    have hposmode : gridSum q stride positive negative m r = 0 :=
      gridSum_zero q stride positive negative bound hmode m r
        (by change r ≤ |r|; rw [abs_of_pos hr])
        (by change |r| + r - 1 < bound; rw [abs_of_pos hr]; omega)
    have hnegmode : gridSum q stride positive negative m (-r) = 0 :=
      gridSum_zero q stride positive negative bound hmode m (-r)
        (by change r ≤ |-r|; rw [abs_neg, abs_of_pos hr])
        (by change |-r| + r - 1 < bound; rw [abs_neg, abs_of_pos hr]; omega)
    rw [gridSum_succ]
    change gridSum q stride positive negative m 0 +
      positive m * gridSum q stride positive negative m (0 + r) +
      negative m * gridSum q stride positive negative m (0 - r) = (q : ℂ)
    simp [ih hprev, hposmode, hnegmode]

set_option maxHeartbeats 2500000 in
private theorem gridCharacter_mul_phase (q : ℕ) [NeZero q] (a : ZMod q)
    (k : ℤ) (θ : ℝ) :
    gridCharacter q a k * Complex.exp ((θ : ℂ) * Complex.I) =
      Complex.exp (((2 * Real.pi * (a.val : ℝ) * (k : ℝ) / (q : ℝ) + θ : ℝ) : ℂ) *
        Complex.I) := by
  unfold gridCharacter
  have harg : a * (k : ZMod q) = ((↑(a.val) * k : ℤ) : ZMod q) := by
    rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [harg, ZMod.stdAddChar_coe, ← Complex.exp_add]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 2500000 in
private theorem gridCharacter_phased_pair (q : ℕ) [NeZero q] (a : ZMod q)
    (k : ℤ) (θ : ℝ) :
    gridCharacter q a k * Complex.exp ((θ : ℂ) * Complex.I) +
      gridCharacter q a (-k) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) =
      ((2 * Real.cos (2 * Real.pi * (a.val : ℝ) * (k : ℝ) / (q : ℝ) + θ) : ℝ) : ℂ) := by
  let x : ℝ := 2 * Real.pi * (a.val : ℝ) * (k : ℝ) / (q : ℝ) + θ
  have hneg : 2 * Real.pi * (a.val : ℝ) * ((-k : ℤ) : ℝ) / (q : ℝ) + -θ = -x := by
    dsimp [x]
    push_cast
    ring
  rw [gridCharacter_mul_phase q a k θ, gridCharacter_mul_phase q a (-k) (-θ), hneg,
    Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  change ((Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I) +
    ((Real.cos x : ℂ) + ((-Real.sin x : ℝ) : ℂ) * Complex.I) = ((2 * Real.cos x : ℝ) : ℂ)
  push_cast
  ring

set_option maxHeartbeats 2500000 in
theorem cosine_product_sum_of_frequency_gap (q : ℕ) [NeZero q]
    (stride : ℤ) (c : ℝ) (phase : ℕ → ℝ) (m : ℕ) (bound : ℤ)
    (hmode : ∀ k : ℤ, k ≠ 0 → |k| < bound → ((stride * k : ℤ) : ZMod q) ≠ 0)
    (hq : (2 : ℤ) ^ m - 1 < bound) :
    (∑ a : ZMod q, ∏ j ∈ range m,
      (1 + c * Real.cos
        (2 * Real.pi * (a.val : ℝ) * ((stride : ℝ) * (2 : ℝ) ^ j) / (q : ℝ) + phase j))) =
      (q : ℝ) := by
  let positive (j : ℕ) := (c : ℂ) / 2 * Complex.exp ((phase j : ℂ) * Complex.I)
  let negative (j : ℕ) := (c : ℂ) / 2 * Complex.exp (((-phase j : ℝ) : ℂ) * Complex.I)
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_natCast]
  trans ∑ a : ZMod q, ∏ j ∈ range m,
      (1 + (positive j * gridCharacter q a (stride * (2 : ℤ) ^ j) +
        negative j * gridCharacter q a (-(stride * (2 : ℤ) ^ j))))
  · refine sum_congr rfl fun a _ => ?_
    rw [Complex.ofReal_prod]
    refine prod_congr rfl fun j _ => ?_
    let k : ℤ := stride * (2 : ℤ) ^ j
    have hfactor : positive j * gridCharacter q a k + negative j * gridCharacter q a (-k) =
        (c : ℂ) / 2 *
          (gridCharacter q a k * Complex.exp ((phase j : ℂ) * Complex.I) +
            gridCharacter q a (-k) * Complex.exp (((-phase j : ℝ) : ℂ) * Complex.I)) := by
      dsimp [positive, negative]
      ring
    change ((1 + c * Real.cos
        (2 * Real.pi * (a.val : ℝ) * ((stride : ℝ) * (2 : ℝ) ^ j) / (q : ℝ) + phase j) : ℝ) : ℂ) =
      1 + (positive j * gridCharacter q a k + negative j * gridCharacter q a (-k))
    rw [hfactor, gridCharacter_phased_pair]
    dsimp [k]
    push_cast
    ring
  · simpa only [mul_neg] using
      character_product_sum_of_frequency_gap q stride positive negative m bound hmode hq

set_option maxHeartbeats 2500000 in
private theorem log_one_add_ge_quadratic {z : ℝ} (hlo : -(1 / 8 : ℝ) ≤ z)
    (hhi : z ≤ (1 / 8 : ℝ)) : z - z ^ 2 ≤ Real.log (1 + z) := by
  have hpos : 0 < 1 + z := by linarith
  have hbase : 0 ≤ 1 + (z ^ 2 - z) / 2 := by nlinarith [sq_nonneg z]
  have hexp : (1 + (z ^ 2 - z) / 2) ^ 2 ≤ Real.exp (z ^ 2 - z) := by
    calc
      _ ≤ Real.exp ((z ^ 2 - z) / 2) ^ 2 := by
        apply pow_le_pow_left₀ hbase _ 2
        simpa only [add_comm] using Real.add_one_le_exp ((z ^ 2 - z) / 2)
      _ = _ := by
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
  have hsq : z ^ 2 ≤ 1 / 64 := by
    nlinarith [mul_nonneg (show 0 ≤ 1 / 8 + z by linarith)
      (show 0 ≤ 1 / 8 - z by linarith)]
  have hcub : -(1 / 8 : ℝ) * z ^ 2 ≤ z ^ 3 := by
    nlinarith [mul_nonneg (show 0 ≤ z + 1 / 8 by linarith) (sq_nonneg z)]
  have hpoly : 0 ≤ 1 + 3 * z - z ^ 2 + z ^ 3 := by nlinarith
  have hmult : 1 ≤ (1 + z) * Real.exp (z ^ 2 - z) := by
    calc
      1 ≤ (1 + z) * (1 + (z ^ 2 - z) / 2) ^ 2 := by
        nlinarith [mul_nonneg (sq_nonneg z) hpoly]
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp hpos.le
  apply (Real.le_log_iff_exp_le hpos).2
  calc
    Real.exp (z - z ^ 2) = Real.exp (z - z ^ 2) * 1 := by rw [mul_one]
    _ ≤ Real.exp (z - z ^ 2) * ((1 + z) * Real.exp (z ^ 2 - z)) :=
      mul_le_mul_of_nonneg_left hmult (Real.exp_pos _).le
    _ = 1 + z := by
      rw [mul_left_comm, ← Real.exp_add, sub_add_sub_cancel, sub_self, Real.exp_zero, mul_one]

set_option maxHeartbeats 2500000 in
private theorem grid_large_cos_count_of_mean (q : ℕ) [NeZero q] (m : ℕ)
    (c : ZMod q → ℕ → ℝ) (hlo : ∀ a j, -1 ≤ c a j) (hhi : ∀ a j, c a j ≤ 1)
    (hsum : (∑ a : ZMod q, ∏ j ∈ range m, (1 + c a j / 8)) = (q : ℝ)) :
    (((univ.filter fun a : ZMod q => (m : ℝ) / 4 ≤ ∑ j ∈ range m, c a j).card : ℕ) : ℝ)
      ≤ (q : ℝ) * Real.exp (-(m : ℝ) / 64) := by
  classical
  let product (a : ZMod q) := ∏ j ∈ range m, (1 + c a j / 8)
  let good := univ.filter fun a : ZMod q => (m : ℝ) / 4 ≤ ∑ j ∈ range m, c a j
  change (good.card : ℝ) ≤ (q : ℝ) * Real.exp (-(m : ℝ) / 64)
  have hfactor (a : ZMod q) (j : ℕ) : 0 < 1 + c a j / 8 := by linarith [hlo a j]
  have hprod (a : ZMod q) : 0 < product a := prod_pos fun j _ => hfactor a j
  have hpoint (a : ZMod q) (j : ℕ) : c a j / 8 - 1 / 64 ≤ Real.log (1 + c a j / 8) := by
    refine le_trans ?_ (log_one_add_ge_quadratic
      (by linarith [hlo a j]) (by linarith [hhi a j]))
    nlinarith [mul_nonneg (show 0 ≤ 1 + c a j by linarith [hlo a j])
      (show 0 ≤ 1 - c a j by linarith [hhi a j])]
  have hg (a : ZMod q) (ha : a ∈ good) : Real.exp ((m : ℝ) / 64) ≤ product a := by
    have ha' := (mem_filter.mp ha).2
    apply (Real.le_log_iff_exp_le (hprod a)).1
    rw [Real.log_prod (fun j _ => (hfactor a j).ne')]
    calc
      (m : ℝ) / 64 ≤ ∑ j ∈ range m, (c a j / 8 - 1 / 64) := by
        rw [sum_sub_distrib, ← sum_div]
        simp only [sum_const, card_range, nsmul_eq_mul]
        linarith
      _ ≤ _ := sum_le_sum fun j _ => hpoint a j
  have hmass : Real.exp ((m : ℝ) / 64) * (good.card : ℝ) ≤ (q : ℝ) := calc
    _ = ∑ a ∈ good, Real.exp ((m : ℝ) / 64) := by simp [mul_comm]
    _ ≤ ∑ a ∈ good, product a := sum_le_sum hg
    _ ≤ ∑ a : ZMod q, product a :=
      sum_le_sum_of_subset_of_nonneg (subset_univ good) fun a _ _ => (hprod a).le
    _ = _ := hsum
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.exp_pos ((m : ℝ) / 64))).2 (by simpa [mul_comm] using hmass)

set_option maxHeartbeats 2500000 in
private theorem shifted_frequency_ne_zero (q d shift : ℕ) [NeZero q]
    (hd : d ∣ q) (hodd : Odd d) (k : ℤ) (hk : k ≠ 0) (hsize : |k| < (d : ℤ)) :
    ((((2 : ℤ) ^ shift * k : ℤ) : ZMod q)) ≠ 0 := by
  intro h
  have hdvd : (d : ℤ) ∣ (2 : ℤ) ^ shift * k :=
    (Int.natCast_dvd_natCast.mpr hd).trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have habs : d ∣ (2 : ℕ) ^ shift * k.natAbs := by
    have htwo : (2 : ℤ).natAbs = 2 := by decide
    simpa only [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_pow, htwo] using
      Int.natAbs_dvd_natAbs.mpr hdvd
  have hkabs : d ∣ k.natAbs := (hodd.coprime_two_right.pow_right shift).dvd_of_dvd_mul_left habs
  exact hk (Int.eq_zero_of_abs_lt_dvd (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hkabs)) hsize)

set_option maxHeartbeats 2500000 in
theorem grid_shifted_large_cos_count (q d m shift : ℕ) (β : ℝ) [NeZero q]
    (hd : d ∣ q) (hodd : Odd d) (hgap : (2 : ℤ) ^ m - 1 < (d : ℤ)) :
    (((univ.filter fun a : ZMod q =>
      (m : ℝ) / 4 ≤ ∑ j ∈ range m,
        Real.cos (2 * Real.pi * (2 : ℝ) ^ (shift + j) * ((a.val : ℝ) / (q : ℝ) + β))).card : ℕ) : ℝ)
      ≤ (q : ℝ) * Real.exp (-(m : ℝ) / 64) := by
  apply grid_large_cos_count_of_mean q m _ (fun _ _ => Real.neg_one_le_cos _)
    (fun _ _ => Real.cos_le_one _)
  let phase (j : ℕ) : ℝ := 2 * Real.pi * (2 : ℝ) ^ (shift + j) * β
  have hsum := cosine_product_sum_of_frequency_gap q ((2 : ℤ) ^ shift) (1 / 8) phase m d
    (shifted_frequency_ne_zero q d shift hd hodd) hgap
  refine Eq.trans ?_ hsum
  refine sum_congr rfl fun a _ => prod_congr rfl fun j _ => ?_
  have harg : 2 * Real.pi * (2 : ℝ) ^ (shift + j) * ((a.val : ℝ) / (q : ℝ) + β) =
      2 * Real.pi * (a.val : ℝ) * ((((2 : ℤ) ^ shift : ℤ) : ℝ) * (2 : ℝ) ^ j) /
        (q : ℝ) + phase j := by
    dsimp only [phase]
    simp only [Int.cast_pow, Int.cast_ofNat, pow_add]
    ring
  rw [harg]
  ring

set_option maxHeartbeats 2500000 in
private theorem sum_range_blocks (f : ℕ → ℝ) (m k : ℕ) :
    (∑ j ∈ range (k * m), f j) = ∑ b ∈ range k, ∑ j ∈ range m, f (b * m + j) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

/- The full orbit count, with the size of the final incomplete block controlled by
8m ≤ L. The odd divisor d controls the frequency gap in every full block. -/
set_option maxHeartbeats 2500000 in
theorem grid_full_orbit_large_cos_count (q d L m shift : ℕ) (β : ℝ) [NeZero q]
    (hd : d ∣ q) (hodd : Odd d) (hgap : (2 : ℤ) ^ m - 1 < (d : ℤ))
    (hblockLen : 8 * m ≤ L) :
    (((univ.filter fun a : ZMod q =>
      (49 / 100 : ℝ) * (L : ℝ) ≤ ∑ j ∈ range L,
        Real.cos (2 * Real.pi * (2 : ℝ) ^ (shift + j) * ((a.val : ℝ) / (q : ℝ) + β))).card : ℕ) : ℝ)
      ≤ 8 * (q : ℝ) * Real.exp (-(m : ℝ) / 64) := by
  classical
  let c (a : ZMod q) (j : ℕ) :=
    Real.cos (2 * Real.pi * (2 : ℝ) ^ (shift + j) * ((a.val : ℝ) / (q : ℝ) + β))
  let good := univ.filter fun a : ZMod q =>
    (49 / 100 : ℝ) * (L : ℝ) ≤ ∑ j ∈ range L, c a j
  change (good.card : ℝ) ≤ 8 * (q : ℝ) * Real.exp (-(m : ℝ) / 64)
  by_cases hm0 : m = 0
  · have hcard : good.card ≤ q := by
      simpa [ZMod.card] using card_le_card (subset_univ good)
    have hcard' : (good.card : ℝ) ≤ (q : ℝ) := by exact_mod_cast hcard
    rw [hm0]
    simp only [Nat.cast_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
    linarith [Nat.cast_nonneg (α := ℝ) q]
  have hm : 0 < m := Nat.pos_of_ne_zero hm0
  let k := L / m
  let tail := L % m
  have hlength : k * m + tail = L := by
    simpa [k, tail, Nat.add_comm, Nat.mul_comm] using Nat.mod_add_div L m
  have hlength' : (k : ℝ) * (m : ℝ) + (tail : ℝ) = (L : ℝ) := by exact_mod_cast hlength
  have htail : (8 : ℝ) * (tail : ℝ) ≤ (L : ℝ) := by
    have htail_lt : tail < m := Nat.mod_lt _ hm
    have : 8 * tail ≤ L := by omega
    exact_mod_cast this
  have hk : 0 < (k : ℝ) := by
    exact_mod_cast Nat.div_pos (show m ≤ L by omega) hm
  let mark (a : ZMod q) (b : ℕ) : ℝ :=
    if (m : ℝ) / 4 ≤ ∑ j ∈ range m, c a (b * m + j) then 1 else 0
  have hmark (a : ZMod q) (b : ℕ) : 0 ≤ mark a b := by
    unfold mark
    split <;> norm_num
  have hblock (a : ZMod q) (b : ℕ) :
      (∑ j ∈ range m, c a (b * m + j)) ≤ (m : ℝ) / 4 + (3 * (m : ℝ) / 4) * mark a b := by
    unfold mark
    split
    · calc
        _ ≤ ∑ _j ∈ range m, (1 : ℝ) := sum_le_sum fun _j _ => Real.cos_le_one _
        _ = _ := by simp; ring
    · rename_i h
      simp only [mul_zero, add_zero]
      exact le_of_lt (lt_of_not_ge h)
  have hweight (a : ZMod q) (ha : a ∈ good) : (k : ℝ) / 8 ≤ ∑ b ∈ range k, mark a b := by
    have hres := (mem_filter.mp ha).2
    have htail_sum : (∑ j ∈ range tail, c a (k * m + j)) ≤ (tail : ℝ) := by
      calc
        _ ≤ ∑ _j ∈ range tail, (1 : ℝ) := sum_le_sum fun _j _ => Real.cos_le_one _
        _ = _ := by simp
    have hmain_sum : (∑ b ∈ range k, ∑ j ∈ range m, c a (b * m + j)) ≤
        (k : ℝ) * (m : ℝ) / 4 + (3 * (m : ℝ) / 4) * (∑ b ∈ range k, mark a b) := by
      calc
        _ ≤ ∑ b ∈ range k, ((m : ℝ) / 4 + (3 * (m : ℝ) / 4) * mark a b) :=
          sum_le_sum fun b _ => hblock a b
        _ = _ := by
          rw [sum_add_distrib, ← mul_sum]
          simp only [sum_const, card_range, nsmul_eq_mul]
          ring
    have hwhole : (49 / 100 : ℝ) * (L : ℝ) ≤
        (k : ℝ) * (m : ℝ) / 4 + (3 * (m : ℝ) / 4) * (∑ b ∈ range k, mark a b) + tail := by
      rw [← hlength, sum_range_add, sum_range_blocks] at hres
      have hres' : (49 / 100 : ℝ) * (L : ℝ) ≤
          (∑ b ∈ range k, ∑ j ∈ range m, c a (b * m + j)) +
            (∑ j ∈ range tail, c a (k * m + j)) := by simpa only [hlength] using hres
      exact hres'.trans (add_le_add hmain_sum htail_sum)
    have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
    apply le_of_mul_le_mul_left _ hm'
    nlinarith only [hwhole, hlength', htail, Nat.cast_nonneg (α := ℝ) L]
  have hcolumn (b : ℕ) : (∑ a : ZMod q, mark a b) ≤
      (q : ℝ) * Real.exp (-(m : ℝ) / 64) := by
    calc
      _ = ((univ.filter fun a : ZMod q =>
          (m : ℝ) / 4 ≤ ∑ j ∈ range m, c a (b * m + j)).card : ℝ) := by
        simp only [mark, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      _ ≤ _ := by
        simpa only [c, Nat.add_assoc] using
          grid_shifted_large_cos_count q d m (shift + b * m) β hd hodd hgap
  have hmass : (k : ℝ) / 8 * (good.card : ℝ) ≤
      (k : ℝ) * ((q : ℝ) * Real.exp (-(m : ℝ) / 64)) := calc
    _ = ∑ a ∈ good, (k : ℝ) / 8 := by simp [mul_comm]
    _ ≤ ∑ a ∈ good, ∑ b ∈ range k, mark a b := sum_le_sum hweight
    _ ≤ ∑ a : ZMod q, ∑ b ∈ range k, mark a b := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ good)
      exact fun a _ _ => sum_nonneg fun b _ => hmark a b
    _ = ∑ b ∈ range k, ∑ a : ZMod q, mark a b := sum_comm
    _ ≤ ∑ _b ∈ range k, (q : ℝ) * Real.exp (-(m : ℝ) / 64) :=
      sum_le_sum fun b _ => hcolumn b
    _ = _ := by simp
  apply le_of_mul_le_mul_left _ hk
  calc
    (k : ℝ) * (good.card : ℝ) = 8 * ((k : ℝ) / 8 * (good.card : ℝ)) := by ring
    _ ≤ 8 * ((k : ℝ) * ((q : ℝ) * Real.exp (-(m : ℝ) / 64))) :=
      mul_le_mul_of_nonneg_left hmass (by norm_num)
    _ = _ := by ring

/- Taking the block size to be one tenth of the binary logarithm of the
odd divisor gives a fixed power saving uniformly in the orbit shift. -/
set_option maxHeartbeats 2500000 in
theorem grid_full_orbit_power_count (q d L shift : ℕ) (β : ℝ) [NeZero q]
    (hd : d ∣ q) (hodd : Odd d) (hblockLen : 8 * (Nat.log 2 d / 10) ≤ L) :
    (((univ.filter fun a : ZMod q =>
      (49 / 100 : ℝ) * (L : ℝ) ≤ ∑ j ∈ range L,
        Real.cos (2 * Real.pi * (2 : ℝ) ^ (shift + j) * ((a.val : ℝ) / (q : ℝ) + β))).card : ℕ) : ℝ)
      ≤ 8 * Real.exp (1 / 64) * (q : ℝ) * (d : ℝ) ^ (-(1 / (640 * Real.log 2))) := by
  let m := Nat.log 2 d / 10
  have hdpos : 0 < d := by
    obtain ⟨j, hj⟩ := hodd
    omega
  have hdpos' : 0 < (d : ℝ) := by exact_mod_cast hdpos
  have hg : (2 : ℤ) ^ m - 1 < (d : ℤ) := by
    have hnat : (2 : ℕ) ^ m ≤ d :=
      (Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _)).trans
        (Nat.pow_log_le_self 2 hdpos.ne')
    have hint : (2 : ℤ) ^ m ≤ (d : ℤ) := by exact_mod_cast hnat
    omega
  have hlog : Real.log (d : ℝ) ≤ 10 * ((m : ℝ) + 1) * Real.log 2 := by
    have hexponent : Nat.log 2 d + 1 ≤ 10 * (m + 1) := by
      dsimp [m]
      omega
    have hnat : d ≤ (2 : ℕ) ^ (10 * (m + 1)) :=
      (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) d).le.trans
        (Nat.pow_le_pow_right (by decide) hexponent)
    have hreal : (d : ℝ) ≤ (2 : ℝ) ^ (10 * (m + 1)) := by exact_mod_cast hnat
    simpa only [Real.log_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using
      Real.log_le_log hdpos' hreal
  have hlog_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hdecay : Real.exp (-(m : ℝ) / 64) ≤
      Real.exp (1 / 64) * (d : ℝ) ^ (-(1 / (640 * Real.log 2))) := by
    rw [Real.rpow_def_of_pos hdpos', ← Real.exp_add, Real.exp_le_exp]
    have hratio : Real.log (d : ℝ) / (640 * Real.log 2) ≤ ((m : ℝ) + 1) / 64 := by
      rw [div_le_iff₀ (show 0 < 640 * Real.log 2 by positivity)]
      nlinarith only [hlog]
    rw [show Real.log (d : ℝ) * -(1 / (640 * Real.log 2)) =
      -(Real.log (d : ℝ) / (640 * Real.log 2)) by ring]
    linarith only [hratio]
  calc
    _ ≤ 8 * (q : ℝ) * Real.exp (-(m : ℝ) / 64) :=
      grid_full_orbit_large_cos_count q d L m shift β hd hodd hg hblockLen
    _ ≤ 8 * (q : ℝ) * (Real.exp (1 / 64) * (d : ℝ) ^ (-(1 / (640 * Real.log 2)))) :=
      mul_le_mul_of_nonneg_left hdecay (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 2500000 in
theorem reduced_numerator_card_le_riesz (q d L : ℕ) (β : ℝ) (hq : 1 < q) (s : Finset ℕ)
    (hd : d ∣ q) (hodd : Odd d)
    (hs : ∀ a ∈ s, a ≤ q ∧ a.Coprime q ∧
      (49/100 : ℝ) * (L : ℝ) ≤ ∑ j ∈ range L,
        Real.cos (2 * Real.pi * (2 : ℝ)^(j+1) * ((a : ℝ) / q + β)))
    (hblock : 8 * (Nat.log 2 d / 10) ≤ L) :
    (s.card : ℝ) ≤ 8 * Real.exp (1/64) * (q : ℝ) * (d : ℝ)^(-(1 / (640 * Real.log 2))) := by
  classical
  let _ : NeZero q := ⟨by omega⟩
  let A := univ.filter (fun a : ZMod q =>
    (49/100 : ℝ) * (L : ℝ) ≤ ∑ j ∈ range L,
      Real.cos (2 * Real.pi * (2 : ℝ)^(1+j) * ((a.val : ℝ) / q + β)))
  have halt (a : ℕ) (ha : a ∈ s) : a < q := by
    obtain ⟨hle, hcop, _⟩ := hs a ha
    by_contra! hge
    have h : a = q := by omega
    subst a
    have hq1 : q = 1 := by simpa only [Nat.coprime_iff_gcd_eq_one, Nat.gcd_self] using hcop
    omega
  have hcard : s.card ≤ A.card := by
    apply card_le_card_of_injOn (fun a : ℕ => (a : ZMod q))
    · intro a ha
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      rw [ZMod.val_natCast_of_lt (halt a ha)]
      apply (hs a ha).2.2.trans_eq
      refine sum_congr rfl fun j _ => ?_
      rw [Nat.add_comm 1 j]
    · intro a ha b hb hab
      have he := congrArg ZMod.val hab
      rw [ZMod.val_natCast_of_lt (halt a ha), ZMod.val_natCast_of_lt (halt b hb)] at he
      exact he
  exact (Nat.cast_le.mpr hcard : (s.card : ℝ) ≤ A.card).trans
    (grid_full_orbit_power_count q d L 1 β hd hodd hblock)

set_option maxHeartbeats 2500000 in
theorem reduced_numerator_card_le_strict_packet (q d L : ℕ) (β : ℝ) (hq : 1 < q)
    (hL : 0 < L) (s : Finset ℕ) (hd : d ∣ q) (hodd : Odd d)
    (hs : ∀ a ∈ s, a ≤ q ∧ a.Coprime q ∧
      (1/2 : ℝ) < (∑ j ∈ range L,
        Real.cos (2 * Real.pi * (2 : ℝ)^(j+1) * ((a : ℝ) / q + β))) / (L : ℝ))
    (hblock : 8 * (Nat.log 2 d / 10) ≤ L) :
    (s.card : ℝ) ≤ 8 * Real.exp (1/64) * (q : ℝ) * (d : ℝ)^(-(1 / (640 * Real.log 2))) := by
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  refine reduced_numerator_card_le_riesz q d L β hq s hd hodd ?_ hblock
  intro a ha
  obtain ⟨haq, hac, hap⟩ := hs a ha
  have h := (lt_div_iff₀ hLR).mp hap
  exact ⟨haq, hac, by linarith only [h, hLR]⟩

end PacketShiftedRieszGrid

end

section

namespace PacketFixedWindowGauss

open Complex Finset
open scoped BigOperators

-- Gauss sum argument adapted from B13BilateralVaughanReduction at
-- 6a93e700fcd050321ea9f79da363efe72497de57 under the repository license.

noncomputable section

set_option maxHeartbeats 2500000 in
def additivePhase (x : ℝ) : ℂ := circleMap 0 1 (2 * Real.pi * x)

set_option maxHeartbeats 2500000 in
theorem additivePhase_add (x y : ℝ) : additivePhase (x + y) = additivePhase x * additivePhase y := by
  dsimp [additivePhase]
  rw [circleMap_zero_mul, one_mul, mul_add]

set_option maxHeartbeats 2500000 in
theorem sum_natCast_range_eq_zmod {R : Type*} [AddCommMonoid R] {q : ℕ} [NeZero q] (f : ZMod q → R) :
    ∑ u ∈ range q, f (u : ZMod q) = ∑ z : ZMod q, f z := by
  apply sum_bij (s := range q) (t := (univ : Finset (ZMod q))) (fun u _ => (u : ZMod q))
  · simp
  · intro u uMember v vMember equal
    have valEqual := congrArg ZMod.val equal
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp uMember),
      Nat.mod_eq_of_lt (mem_range.mp vMember)] using valEqual
  · intro z _
    exact ⟨z.val, mem_range.mpr (ZMod.val_lt z), ZMod.natCast_zmod_val z⟩
  · intro u _
    rfl


section

open scoped Classical

namespace DyadicMixedB4GaussLift

noncomputable section

set_option maxHeartbeats 2500000 in
theorem sum_range_blocks {R : Type*} [AddCommMonoid R] (d f : ℕ) (F : ℕ → R) :
    ∑ x ∈ range (d * f), F x = ∑ j ∈ range f, ∑ a ∈ range d, F (d * j + a) := by
  induction f with
  | zero => simp
  | succ f ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

set_option maxHeartbeats 2500000 in
theorem stdAddChar_nat_fraction {q : ℕ} [NeZero q] (k : ℕ) :
    ZMod.stdAddChar (k : ZMod q) = additivePhase ((k : ℝ) / q) := by
  rw [← Int.cast_natCast k, ZMod.stdAddChar_coe]
  unfold additivePhase
  rw [circleMap_zero, Complex.ofReal_one, one_mul]
  push_cast
  congr 1
  ring

set_option maxHeartbeats 2500000 in
theorem stdAddChar_mul_nat_fraction {q : ℕ} [NeZero q] (k a : ℕ) :
    ZMod.stdAddChar ((k : ZMod q) * (a : ZMod q)) = additivePhase ((k : ℝ) * a / q) := by
  rw [← Nat.cast_mul, stdAddChar_nat_fraction, Nat.cast_mul]

set_option maxHeartbeats 600000 in
theorem sum_phase_fraction_eq_if_dvd {q : ℕ} [NeZero q] (k : ℕ) :
    (∑ a ∈ range q, additivePhase ((k : ℝ) * a / q)) = if q ∣ k then (q : ℂ) else 0 := by
  simp_rw [← stdAddChar_mul_nat_fraction]
  rw [sum_natCast_range_eq_zmod (fun z => ZMod.stdAddChar ((k : ZMod q) * z))]
  simp_rw [mul_comm (k : ZMod q)]
  rw [AddChar.sum_mulShift (k : ZMod q) (ZMod.isPrimitive_stdAddChar q), ZMod.card]
  have zeroIff : (k : ZMod q) = 0 ↔ q ∣ k := by rw [ZMod.natCast_eq_zero_iff]
  by_cases divides : q ∣ k
  · simp [divides, zeroIff.mpr divides]
  · have nonzero : (k : ZMod q) ≠ 0 := fun zero => divides (zeroIff.mp zero)
    simp [divides, nonzero]

set_option maxHeartbeats 2500000 in
theorem gaussSum_as_fraction_sum {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (k : ℕ) :
    gaussSum χ (ZMod.stdAddChar.mulShift (k : ZMod d)) =
      ∑ a ∈ range d, χ (a : ZMod d) * additivePhase ((k : ℝ) * a / d) := by
  unfold gaussSum
  rw [← sum_natCast_range_eq_zmod]
  simp_rw [AddChar.mulShift_apply, stdAddChar_mul_nat_fraction]

set_option maxHeartbeats 600000 in
theorem lift_gaussSum {d f : ℕ} [NeZero d] [NeZero f]
    (χ : DirichletCharacter ℂ d) (k : ℕ) :
    (∑ u ∈ range (d * f), χ (u : ZMod d) * additivePhase ((k : ℝ) * u / ((d : ℝ) * f))) =
      if f ∣ k then (f : ℂ) * gaussSum χ (ZMod.stdAddChar.mulShift ((k / f : ℕ) : ZMod d)) else 0 := by
  have dNonzero : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have fNonzero : (f : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne f
  rw [sum_range_blocks, Finset.sum_comm]
  have liftEntry (a j : ℕ) :
      χ ((d * j + a : ℕ) : ZMod d) * additivePhase ((k : ℝ) * (d * j + a : ℕ) / ((d : ℝ) * f)) =
        (χ (a : ZMod d) * additivePhase ((k : ℝ) * a / ((d : ℝ) * f))) *
          additivePhase ((k : ℝ) * j / f) := by
    have angle : (k : ℝ) * (d * j + a : ℕ) / ((d : ℝ) * f) =
        (k : ℝ) * a / ((d : ℝ) * f) + (k : ℝ) * j / f := by
      push_cast
      field_simp
      ring
    rw [angle, additivePhase_add, ← mul_assoc]
    have same : ((d * j + a : ℕ) : ZMod d) = (a : ZMod d) := by push_cast; simp
    rw [same]
  simp_rw [liftEntry, ← mul_sum, sum_phase_fraction_eq_if_dvd]
  by_cases divisible : f ∣ k
  · simp only [ite_eq_left divisible, ← Finset.sum_mul, gaussSum_as_fraction_sum]
    rw [mul_comm _ (f : ℂ)]
    apply congrArg (fun z : ℂ => (f : ℂ) * z)
    refine sum_congr rfl fun a _ => ?_
    have h : (k : ℝ) = ((k / f : ℕ) : ℝ) * f := by
      exact_mod_cast (Nat.div_mul_cancel divisible).symm
    have sameAngle : (k : ℝ) * a / ((d : ℝ) * f) = (((k / f : ℕ) : ℝ)) * a / d := by
      conv_lhs => rw [h]
      field_simp
    rw [sameAngle]
  · simp [divisible]

end
end DyadicMixedB4GaussLift

end

section

open Finset ArithmeticFunction DyadicMixedB4GaussLift
open scoped ArithmeticFunction.Moebius Classical

namespace DyadicMixedB4MoebiusGauss

noncomputable section

set_option maxHeartbeats 2500000 in
def moebiusComplex (m : ℕ) : ℂ := (μ m : ℂ)

set_option maxHeartbeats 2500000 in
theorem norm_moebiusComplex_le_one (m : ℕ) : ‖moebiusComplex m‖ ≤ 1 := by
  rw [moebiusComplex, Complex.norm_intCast]
  exact_mod_cast (abs_moebius_le_one (n := m))

set_option maxHeartbeats 2500000 in
theorem moebius_coprime_indicator {M : ℕ} (MPositive : 0 < M) (u : ℕ) :
    (∑ e ∈ M.divisors.filter (fun e => e ∣ u), moebiusComplex e) =
      if u.Coprime M then (1 : ℂ) else 0 := by
  let g := u.gcd M
  have gPositive : 0 < g := Nat.gcd_pos_of_pos_right u MPositive
  have divisorsEquality : M.divisors.filter (fun e => e ∣ u) = g.divisors := by
    ext e
    rw [mem_filter, Nat.mem_divisors, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨eDividesM, _⟩, eDividesU⟩
      exact ⟨Nat.dvd_gcd eDividesU eDividesM, gPositive.ne'⟩
    · rintro ⟨eDividesG, _⟩
      exact ⟨⟨eDividesG.trans (Nat.gcd_dvd_right u M), MPositive.ne'⟩,
        eDividesG.trans (Nat.gcd_dvd_left u M)⟩
  have convolution : (∑ e ∈ g.divisors, μ e) = (1 : ArithmeticFunction ℤ) g := by
    rw [← coe_mul_zeta_apply (f := μ), moebius_mul_coe_zeta]
  rw [divisorsEquality]
  simp_rw [moebiusComplex, ← Int.cast_sum, convolution]
  change (((1 : ArithmeticFunction ℤ) g : ℤ) : ℂ) = if g = 1 then (1 : ℂ) else 0
  by_cases one : g = 1
  · simp [one]
  · simp [one]

set_option maxHeartbeats 2500000 in
theorem changeLevel_nat_indicator {d M : ℕ} (dDivides : d ∣ M) (χ : DirichletCharacter ℂ d)
    (u : ℕ) : DirichletCharacter.changeLevel dDivides χ (u : ZMod M) =
      (if u.Coprime M then (1 : ℂ) else 0) * χ (u : ZMod d) := by
  by_cases coprime : u.Coprime M
  · rw [ite_eq_left coprime, one_mul]
    have same := DirichletCharacter.changeLevel_eq_cast_of_dvd χ dDivides (ZMod.unitOfCoprime u coprime)
    rw [ZMod.coe_unitOfCoprime, ZMod.cast_natCast dDivides] at same
    exact same
  · rw [ite_eq_right coprime, zero_mul]
    exact MulChar.map_nonunit _ (fun unit => coprime ((ZMod.isUnit_iff_coprime u M).mp unit))

set_option maxHeartbeats 2500000 in
theorem sum_filter_dvd_range {R : Type*} [AddCommMonoid R] {e M : ℕ}
    (ePositive : 0 < e) (eDivides : e ∣ M) (F : ℕ → R) :
    (∑ u ∈ (range M).filter (fun u => e ∣ u), F u) = ∑ v ∈ range (M / e), F (e * v) := by
  have quotient : e * (M / e) = M := Nat.mul_div_cancel' eDivides
  symm
  apply sum_bij (s := range (M / e)) (t := (range M).filter (fun u => e ∣ u)) (fun v _ => e * v)
  · intro v vMember
    refine mem_filter.mpr ⟨mem_range.mpr ?_, dvd_mul_right e v⟩
    rw [← quotient]
    exact Nat.mul_lt_mul_of_pos_left (mem_range.mp vMember) ePositive
  · intro v _ w _ eq
    exact Nat.eq_of_mul_eq_mul_left ePositive eq
  · intro u uMember
    obtain ⟨uRange, v, h⟩ := mem_filter.mp uMember
    refine ⟨v, mem_range.mpr ?_, h.symm⟩
    have prodLt : e * v < e * (M / e) := h ▸ quotient.symm ▸ mem_range.mp uRange
    exact Nat.lt_of_mul_lt_mul_left prodLt
  · intro v _
    rfl

set_option maxHeartbeats 2500000 in
theorem sum_inducedGauss_moebius {d M : ℕ} [NeZero M] (dDivides : d ∣ M)
    (χ : DirichletCharacter ℂ d) (k : ℕ) :
    gaussSum (DirichletCharacter.changeLevel dDivides χ) (ZMod.stdAddChar.mulShift (k : ZMod M)) =
      ∑ e ∈ M.divisors, moebiusComplex e * χ (e : ZMod d) *
        (∑ v ∈ range (M / e), χ (v : ZMod d) * additivePhase ((k : ℝ) * v / ((M / e : ℕ) : ℝ))) := by
  rw [gaussSum_as_fraction_sum]
  calc
    _ = ∑ u ∈ range M, ∑ e ∈ M.divisors.filter (fun e => e ∣ u),
        moebiusComplex e * (χ (u : ZMod d) * additivePhase ((k : ℝ) * u / M)) := by
      refine sum_congr rfl fun u _ => ?_
      rw [changeLevel_nat_indicator, ← moebius_coprime_indicator (NeZero.pos M), mul_assoc, sum_mul]
    _ = ∑ e ∈ M.divisors, ∑ u ∈ (range M).filter (fun u => e ∣ u),
        moebiusComplex e * (χ (u : ZMod d) * additivePhase ((k : ℝ) * u / M)) := by
      simp_rw [sum_filter]
      exact sum_comm
    _ = _ := by
      refine sum_congr rfl fun e eMember => ?_
      have eDivides := (Nat.mem_divisors.mp eMember).1
      have ePositive := Nat.pos_of_mem_divisors eMember
      have eNonzero : (e : ℝ) ≠ 0 := by exact_mod_cast ePositive.ne'
      have MNonzero : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
      have quotientPositive : 0 < M / e := Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) eDivides) ePositive
      have quotientNonzero : ((M / e : ℕ) : ℝ) ≠ 0 := by exact_mod_cast quotientPositive.ne'
      have quotient : (M : ℝ) = e * ((M / e : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' eDivides).symm
      rw [sum_filter_dvd_range ePositive eDivides, mul_sum]
      refine sum_congr rfl fun v _ => ?_
      have scales : (k : ℝ) * (e * v : ℕ) / M = (k : ℝ) * v / ((M / e : ℕ) : ℝ) := by
        push_cast
        rw [quotient]
        field_simp
      rw [scales, Nat.cast_mul, map_mul]
      ring

end
end DyadicMixedB4MoebiusGauss

end

section

open Finset DyadicMixedB4GaussLift DyadicMixedB4MoebiusGauss
open scoped Classical

namespace DyadicMixedB4ImprimitiveBound

noncomputable section

set_option maxHeartbeats 2500000 in
theorem norm_primitive_gauss_shift_le {d : ℕ} [NeZero d] {χ : DirichletCharacter ℂ d}
    (primitive : χ.IsPrimitive) (x : ZMod d) :
    ‖gaussSum χ (ZMod.stdAddChar.mulShift x)‖ ≤ Real.sqrt d := by
  rw [gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar primitive, norm_mul,
    DirichletCharacter.norm_gaussSum_stdAddChar primitive]
  exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (DirichletCharacter.norm_le_one _ _)

set_option maxHeartbeats 2500000 in
theorem conductor_cofactor {M d e : ℕ} [NeZero d] [NeZero M] (dDivides : d ∣ M)
    (eMember : e ∈ M.divisors) (coprime : e.Coprime d) :
    0 < M / e / d ∧ d * (M / e / d) = M / e ∧ e * (d * (M / e / d)) = M := by
  have eDivides := (Nat.mem_divisors.mp eMember).1
  have ePositive := Nat.pos_of_mem_divisors eMember
  have quotientPositive : 0 < M / e := Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) eDivides) ePositive
  have joint : e * d ∣ M := coprime.mul_dvd_of_dvd_of_dvd eDivides dDivides
  have dividesQuotient : d ∣ M / e := (Nat.dvd_div_iff_mul_dvd eDivides).mpr (by simpa [mul_comm] using joint)
  have quotient := Nat.mul_div_cancel' dividesQuotient
  exact ⟨Nat.div_pos (Nat.le_of_dvd quotientPositive dividesQuotient) (NeZero.pos d), quotient,
    by rw [quotient, Nat.mul_div_cancel' eDivides]⟩

set_option maxHeartbeats 2500000 in
theorem norm_induced_gauss_term {M d e : ℕ} [NeZero M] [NeZero d] (dDivides : d ∣ M)
    (eMember : e ∈ M.divisors) (k : ℕ) {χ : DirichletCharacter ℂ d} (primitive : χ.IsPrimitive) :
    ‖moebiusComplex e * χ (e : ZMod d) *
        (∑ v ∈ range (M / e), χ (v : ZMod d) *
         additivePhase ((k : ℝ) * v / ((M / e : ℕ) : ℝ)))‖ ≤
      if e.Coprime d ∧ (M / e / d) ∣ k then ((M / e / d : ℕ) : ℝ) * Real.sqrt d else 0 := by
  by_cases coprime : e.Coprime d
  · obtain ⟨fPositive, hFactor, _⟩ := conductor_cofactor dDivides eMember coprime
    let f := M / e / d
    let _ : NeZero f := ⟨fPositive.ne'⟩
    have liftIdentity : (∑ v ∈ range (M / e), χ (v : ZMod d) *
       additivePhase ((k : ℝ) * v / ((M / e : ℕ) : ℝ))) =
        if f ∣ k then (f : ℂ) * gaussSum χ (ZMod.stdAddChar.mulShift ((k / f : ℕ) : ZMod d)) else 0 := by
      convert lift_gaussSum (f := f) χ k using 1
      rw [show (M / e : ℕ) = d * f from hFactor.symm, Nat.cast_mul]
    rw [liftIdentity]
    by_cases divides : f ∣ k
    · have divides' : (M / e / d) ∣ k := divides
      have relevant : e.Coprime d ∧ (M / e / d) ∣ k := ⟨coprime, divides'⟩
      simp only [ite_eq_left divides, ite_eq_left relevant, norm_mul, Complex.norm_natCast]
      have factor : ‖moebiusComplex e‖ * ‖χ (e : ZMod d)‖ ≤ 1 := by
        exact (mul_le_mul_of_nonneg_left (DirichletCharacter.norm_le_one χ _) (norm_nonneg _)).trans
          (by simpa only [mul_one] using norm_moebiusComplex_le_one e)
      refine (mul_le_of_le_one_left (by positivity) factor).trans ?_
      exact mul_le_mul_of_nonneg_left (norm_primitive_gauss_shift_le primitive _) (Nat.cast_nonneg _)
    · have divides' : ¬(M / e / d) ∣ k := divides
      simp [divides, divides']
  · have valZero : χ (e : ZMod d) = 0 := MulChar.map_nonunit _
      (fun h => coprime ((ZMod.isUnit_iff_coprime e d).mp h))
    simp [coprime, valZero]

set_option maxHeartbeats 2500000 in
theorem norm_induced_gauss_le {M d : ℕ} [NeZero M] [NeZero d] (dDivides : d ∣ M)
    {χ : DirichletCharacter ℂ d} (primitive : χ.IsPrimitive) (k : ℕ) (kPositive : 0 < k) :
    ‖gaussSum (DirichletCharacter.changeLevel dDivides χ) (ZMod.stdAddChar.mulShift (k : ZMod M))‖ ≤
      Real.sqrt d * ∑ f ∈ k.divisors.filter (fun f => d * f ∣ M), (f : ℝ) := by
  let cof (e : ℕ) := M / e / d
  let support := M.divisors.filter (fun e => e.Coprime d ∧ cof e ∣ k)
  let bound := k.divisors.filter (fun f => d * f ∣ M)
  have imageSubset : support.image cof ⊆ bound := by
    intro f member
    obtain ⟨e, eMember, rfl⟩ := mem_image.mp member
    obtain ⟨divisor, coprime, divides⟩ := mem_filter.mp eMember
    obtain ⟨_, _, identity⟩ := conductor_cofactor dDivides divisor coprime
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨divides, kPositive.ne'⟩,
      ⟨e, by rw [mul_comm]; exact identity.symm⟩⟩
  have injectiveOn : Set.InjOn cof (support : Set ℕ) := by
    intro e eMember e' e'Member same
    obtain ⟨divisor, coprime, _⟩ := mem_filter.mp eMember
    obtain ⟨divisor', coprime', _⟩ := mem_filter.mp e'Member
    obtain ⟨fPositive, _, identity⟩ := conductor_cofactor dDivides divisor coprime
    obtain ⟨_, _, identity'⟩ := conductor_cofactor dDivides divisor' coprime'
    change e * (d * cof e) = M at identity
    change e' * (d * cof e') = M at identity'
    rw [← same] at identity'
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (NeZero.pos d) fPositive) (identity.trans identity'.symm)
  have sumBound : (∑ e ∈ support, (cof e : ℝ)) ≤ ∑ f ∈ bound, (f : ℝ) := by
    rw [← sum_image injectiveOn]
    exact sum_le_sum_of_subset_of_nonneg imageSubset fun _ _ _ => Nat.cast_nonneg _
  rw [sum_inducedGauss_moebius]
  refine (norm_sum_le _ _).trans ?_
  have boundTerms := sum_le_sum (s := M.divisors)
    (fun e member => norm_induced_gauss_term dDivides member k primitive)
  refine boundTerms.trans ?_
  change (∑ e ∈ M.divisors, if e.Coprime d ∧ cof e ∣ k then (cof e : ℝ) * Real.sqrt d else 0) ≤
    Real.sqrt d * ∑ f ∈ bound, (f : ℝ)
  rw [← sum_filter, ← sum_mul, mul_comm (Real.sqrt d)]
  exact mul_le_mul_of_nonneg_right sumBound (Real.sqrt_nonneg _)

end
end DyadicMixedB4ImprimitiveBound
end

open DyadicMixedB4ImprimitiveBound

set_option maxHeartbeats 2500000 in
theorem norm_dirichlet_gauss_induced {r q : ℕ} [NeZero r] [NeZero q] (rDivides : r ∣ q)
    (χ : DirichletCharacter ℂ r) (k : ℕ) (kPositive : 0 < k) :
    ‖gaussSum (DirichletCharacter.changeLevel rDivides χ) (ZMod.stdAddChar.mulShift (k : ZMod q))‖ ≤
      Real.sqrt χ.conductor * ∑ f ∈ k.divisors.filter (fun f => χ.conductor * f ∣ q), (f : ℝ) := by
  have conductorNonzero : χ.conductor ≠ 0 := fun zero => NeZero.ne r
    (DirichletCharacter.conductor_eq_zero_iff_level_eq_zero.mp zero)
  let _ : NeZero χ.conductor := ⟨conductorNonzero⟩
  have inductionBound := norm_induced_gauss_le (χ.conductor_dvd_level.trans rDivides)
    χ.primitiveCharacter_isPrimitive k kPositive
  rw [DirichletCharacter.changeLevel_trans χ.primitiveCharacter χ.conductor_dvd_level rDivides,
    DirichletCharacter.changeLevel_primitiveCharacter] at inductionBound
  exact inductionBound

set_option maxHeartbeats 2500000 in
theorem norm_dirichlet_gauss_standard {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) :
    ‖gaussSum χ ZMod.stdAddChar‖ ≤ Real.sqrt χ.conductor := by
  have induced := norm_dirichlet_gauss_induced (dvd_refl r) χ 1 (by decide)
  have onlyOne : ((1 : ℕ).divisors.filter (fun f => χ.conductor * f ∣ r)) = {1} := by
    ext f
    simp only [Nat.divisors_one, mem_filter, mem_singleton]
    constructor
    · exact And.left
    · rintro rfl
      exact ⟨rfl, by simpa only [mul_one] using χ.conductor_dvd_level⟩
  rw [onlyOne] at induced
  simpa [DirichletCharacter.changeLevel_self, AddChar.mulShift_one] using induced


end
end PacketFixedWindowGauss

end

section

open Complex Finset Filter MeasureTheory DirichletCharacter Goldbach GoldbachTwistedMellin DeepThreeQuarters
open scoped Classical ComplexConjugate Interval

noncomputable section

namespace PacketFixedWindowPhysical

set_option maxHeartbeats 2500000 in
private theorem fractionProduct (S : Finset ℕ) (hs : ∀ p ∈ S, 2≤p) :
    (∏ p ∈ S, (p:ℝ)/((p:ℝ)-1)) ≤ (S.card:ℝ)+1 := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S hmax ih =>
    have ha := hs a (Finset.mem_insert_self ..)
    have old (p : ℕ) (hp : p∈S) := hs p (Finset.mem_insert_of_mem hp)
    have ha' : 0 < (a:ℝ)-1 := by
      have h : (2:ℝ) ≤ a := by exact_mod_cast ha
      linarith
    have notMem : a ∉ S := fun h => (lt_irrefl a) (hmax a h)
    have sub : S ⊆ Finset.Ico 2 a := fun p hp => Finset.mem_Ico.mpr ⟨old p hp,hmax p hp⟩
    have count := Finset.card_le_card sub
    rw [Nat.card_Ico] at count
    have cr : (S.card:ℝ)+2 ≤ (a:ℝ) := by exact_mod_cast (show S.card+2≤a by omega)
    rw [Finset.prod_insert notMem,Finset.card_insert_of_notMem notMem,Nat.cast_add,Nat.cast_one]
    apply (mul_le_mul_of_nonneg_left (ih old) (div_nonneg (Nat.cast_nonneg _) ha'.le)).trans
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ ha').mpr
    linarith

set_option maxHeartbeats 2500000 in
theorem totientLogLower (q : ℕ) (hq : 0<q) :
    (q:ℝ)/(q.totient:ℝ) ≤ (Nat.log 2 q:ℝ)+1 := by
  let S := q.primeFactors
  have hs (p : ℕ) (hp : p∈S) := (Nat.prime_of_mem_primeFactors hp).two_le
  have card : S.card ≤ Nat.log 2 q := by
    apply Nat.le_log_of_pow_le (by decide)
    calc
      _ = ∏ _p ∈ S, (2:ℕ) := by simp
      _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod hs
      _ ≤ q := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  have hf : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have id : (q:ℝ)/(q.totient:ℝ) = ∏ p ∈ S, (p:ℝ)/((p:ℝ)-1) := by
    rw [Finset.prod_div_distrib]
    have pos : 0 < ∏ p ∈ S, ((p:ℝ)-1) := Finset.prod_pos (fun p hp => by
      have h : (2:ℝ)≤p := by exact_mod_cast hs p hp
      linarith)
    apply (div_eq_div_iff hf.ne' pos.ne').mpr
    have formula := congrArg (fun k : ℕ => (k:ℝ)) (Nat.totient_mul_prod_primeFactors q)
    simp only [Nat.cast_mul,Nat.cast_prod] at formula
    change (q:ℝ)*_ = _*(q.totient:ℝ)
    rw [mul_comm _ (q.totient:ℝ)]
    dsimp [S]
    rw [formula]
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (by have h := hs p hp; omega),Nat.cast_one]
  rw [id]
  exact (fractionProduct S hs).trans (by exact_mod_cast (show S.card+1≤Nat.log 2 q+1 by omega))

set_option maxHeartbeats 2500000 in
private theorem harmonic_pow_two (k : ℕ) :
    (∑ m ∈ Finset.range (2^k), 1/((m:ℝ)+1)) ≤ (k:ℝ)+1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_two, Finset.sum_range_add]
    have block : (∑ j ∈ Finset.range (2^k), 1/(((2^k+j:ℕ):ℝ)+1)) ≤ 1 := by
      calc
        _ ≤ ∑ _j ∈ Finset.range (2^k), 1/((2:ℝ)^k) := by
          apply Finset.sum_le_sum
          intro j _
          apply one_div_le_one_div_of_le (by positivity)
          push_cast
          linarith only [Nat.cast_nonneg (α := ℝ) j]
        _ = _ := by simp
    push_cast at block ⊢
    linarith only [ih,block]

set_option maxHeartbeats 2500000 in
theorem sum_nat_inv_le_binary_log (P : ℕ) :
    (∑ q ∈ Finset.Icc 1 P, 1/(q:ℝ)) ≤ (Nat.log 2 P:ℝ)+2 := by
  let k := Nat.log 2 P
  have hidx : Finset.Icc 1 P = (Finset.range P).map (addRightEmbedding 1) := by
    ext q
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, addRightEmbedding_apply]
    constructor
    · intro h
      exact ⟨q-1, by omega, by omega⟩
    · rintro ⟨j,h,rfl⟩
      omega
  have hP : P ≤ (2:ℕ)^(k+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) P).le
  rw [hidx, sum_map]
  calc
    _ ≤ ∑ j ∈ Finset.range (2^(k+1)), 1/((j:ℝ)+1) := by
      simp only [addRightEmbedding_apply, Nat.cast_add, Nat.cast_one]
      exact sum_le_sum_of_subset_of_nonneg (range_mono hP) (fun j _ _ => by positivity)
    _ ≤ ((k+1:ℕ):ℝ)+1 := harmonic_pow_two (k+1)
    _ = _ := by push_cast; dsimp [k]; ring

set_option maxHeartbeats 2500000 in
theorem conductor_harmonic_weight_le {P r : ℕ} (hr : 0 < r) (s : Finset ℕ)
    (hs : ∀ q ∈ s, 0 < q ∧ q ≤ P ∧ r ∣ q) :
    (∑ q ∈ s, (r:ℝ)/(q:ℝ)) ≤ (Nat.log 2 P:ℝ)+2 := by
  let f : ℕ → ℕ := fun q => q / r
  have hinj : Set.InjOn f (↑s : Set ℕ) := by
    intro x hx y hy he
    have hx' := Nat.div_mul_cancel (hs x hx).2.2
    have hy' := Nat.div_mul_cancel (hs y hy).2.2
    change x/r = y/r at he
    rw [← hx', ← hy', he]
  have hsub : s.image f ⊆ Finset.Icc 1 P := by
    intro j hj
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
    obtain ⟨hq0,hqP,hd⟩ := hs q hq
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hq0 hd) hr, (Nat.div_le_self _ _).trans hqP⟩
  calc
    _ = ∑ j ∈ s.image f, 1/(j:ℝ) := by
      rw [sum_image hinj]
      apply sum_congr rfl
      intro q hq
      obtain ⟨hq0,hqP,hd⟩ := hs q hq
      have hqr : (0:ℝ) < q := by exact_mod_cast hq0
      have hj : (0:ℝ) < f q := by
        exact_mod_cast Nat.div_pos (Nat.le_of_dvd hq0 hd) hr
      have hprod : (q:ℝ) = (f q:ℝ)*(r:ℝ) := by
        exact_mod_cast (Nat.div_mul_cancel hd).symm
      rw [hprod]
      have hrR : (0:ℝ) < r := by exact_mod_cast hr
      field_simp
    _ ≤ ∑ j ∈ Finset.Icc 1 P, 1/(j:ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => by positivity)
    _ ≤ _ := sum_nat_inv_le_binary_log P

set_option maxHeartbeats 2500000 in
theorem weighted_rational_grid_le {P r : ℕ} (hr : 0 < r) (s : Finset ℕ)
    (hs : ∀ q ∈ s, 0 < q ∧ q ≤ P ∧ r ∣ q)
    (V : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c) (hV : ∀ q ∈ s, V q ≤ c * (q:ℝ)) :
    (∑ q ∈ s, V q * (r:ℝ) / (q.totient:ℝ)^2) ≤
      c * (((Nat.log 2 P:ℝ)+1)^2 * ((Nat.log 2 P:ℝ)+2)) := by
  let D : ℝ := (Nat.log 2 P : ℝ)+1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hsingle (q : ℕ) (hq : q ∈ s) :
      V q * (r:ℝ) / (q.totient:ℝ)^2 ≤ (c*D^2) * ((r:ℝ)/(q:ℝ)) := by
    obtain ⟨hq0,hqP,hd⟩ := hs q hq
    have hf : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq0
    have hqr : (0:ℝ) < q := by exact_mod_cast hq0
    have hratio : (q:ℝ)/(q.totient:ℝ) ≤ D :=
      (totientLogLower q hq0).trans
        (add_le_add (by exact_mod_cast Nat.log_mono_right (b := 2) hqP) le_rfl)
    have hsq : ((q:ℝ)/(q.totient:ℝ))^2 ≤ D^2 := pow_le_pow_left₀ (by positivity) hratio 2
    calc
      _ ≤ (c*(q:ℝ))*(r:ℝ)/(q.totient:ℝ)^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hV q hq) (Nat.cast_nonneg _))
          (sq_nonneg _)
      _ = (c*((q:ℝ)/(q.totient:ℝ))^2)*((r:ℝ)/(q:ℝ)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hc) (by positivity)
  calc
    _ ≤ ∑ q ∈ s, (c*D^2) * ((r:ℝ)/(q:ℝ)) := sum_le_sum hsingle
    _ = (c*D^2)*(∑ q ∈ s, (r:ℝ)/(q:ℝ)) := (mul_sum ..).symm
    _ ≤ (c*D^2)*((Nat.log 2 P:ℝ)+2) :=
      mul_le_mul_of_nonneg_left (conductor_harmonic_weight_le hr s hs) (mul_nonneg hc (sq_nonneg _))
    _ = _ := by dsimp only [D]; ring

set_option maxHeartbeats 2500000 in
noncomputable def oddGridExponent : ℝ := 1 / (640 * Real.log 2)

set_option maxHeartbeats 2500000 in
noncomputable def oddGridConstant : ℝ := 8 * Real.exp (1/64)

set_option maxHeartbeats 2500000 in
theorem oddGridExponent_pos : 0 < oddGridExponent := by
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold oddGridExponent
  positivity

set_option maxHeartbeats 2500000 in
theorem oddGridConstant_pos : 0 < oddGridConstant := by unfold oddGridConstant; positivity

set_option maxHeartbeats 2500000 in
theorem oddGridExponent_ge_inv640 : (1/640:ℝ) ≤ oddGridExponent := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h
    exact h
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith only [hm])

set_option maxHeartbeats 2500000 in
theorem oddGrid_decay_le {u d B : ℕ} (hu : 0 < u) (hd : u^B < d) :
    (d:ℝ)^(-oddGridExponent) ≤ (u:ℝ)^(-((B:ℝ)*oddGridExponent)) := by
  have huR : (0:ℝ)<u := Nat.cast_pos.mpr hu
  have hdu : ((u:ℝ)^B) ≤ (d:ℝ) := by exact_mod_cast hd.le
  calc
    _ ≤ ((u:ℝ)^B)^(-oddGridExponent) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hdu (neg_nonpos.mpr oddGridExponent_pos.le)
    _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul huR.le]; ring_nf

set_option maxHeartbeats 2500000 in
theorem oddGrid_decay_le_inv_nat_pow {u d B A : ℕ} (hu : 0 < u) (hd : u^B < d)
    (hB : 640 * A ≤ B) :
    (d:ℝ)^(-oddGridExponent) ≤ 1/(u:ℝ)^A := by
  have huR : (1:ℝ) ≤ u := by exact_mod_cast hu
  have hreal : (640:ℝ)*(A:ℝ) ≤ B := by exact_mod_cast hB
  have hexp : (A:ℝ) ≤ (B:ℝ)*oddGridExponent := by
    apply le_trans _ (mul_le_mul_of_nonneg_left oddGridExponent_ge_inv640 (Nat.cast_nonneg _))
    linarith only [hreal]
  calc
    _ ≤ (u:ℝ)^(-((B:ℝ)*oddGridExponent)) := oddGrid_decay_le hu hd
    _ ≤ (u:ℝ)^(-(A:ℝ)) := Real.rpow_le_rpow_of_exponent_le huR (neg_le_neg hexp)
    _ = _ := by rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast, one_div]

set_option maxHeartbeats 2500000 in
def poleOddPart (q : ℕ) : ℕ := q / 2^(q.factorization 2)

set_option maxHeartbeats 2500000 in
theorem poleOddPart_dvd (q : ℕ) : poleOddPart q ∣ q := Nat.ordCompl_dvd q 2

set_option maxHeartbeats 2500000 in
theorem poleOddPart_odd {q : ℕ} (hq : 0 < q) : Odd (poleOddPart q) :=
  Nat.coprime_two_right.mp (Nat.coprime_ordCompl Nat.prime_two hq.ne').symm

set_option maxHeartbeats 2500000 in
def primitiveTag {q : ℕ} (χ : DirichletCharacter ℂ q) :
    Σ r : ℕ, DirichletCharacter ℂ r :=
  ⟨χ.conductor, χ.primitiveCharacter⟩

set_option maxHeartbeats 2500000 in
theorem primitiveTag_injective (q : ℕ) :
    Function.Injective (primitiveTag (q := q)) := by
  let recover (x : Σ r : ℕ, DirichletCharacter ℂ r) : DirichletCharacter ℂ q :=
    if h : x.1 ∣ q then changeLevel h x.2 else 1
  have h : Function.LeftInverse recover primitiveTag := by
    intro χ
    simp only [recover,primitiveTag,dite_eq_left χ.conductor_dvd_level,changeLevel_primitiveCharacter]
  exact h.injective

-- This inversion of the conductor tag follows GoldbachConductorRegroup.
set_option maxHeartbeats 2500000 in
private theorem changeLevel_cast {r s q : ℕ} (h : r = s) (hr : r ∣ q) (hs : s ∣ q)
    (χ : DirichletCharacter ℂ r) :
    changeLevel hs (cast (congrArg (DirichletCharacter ℂ) h) χ) = changeLevel hr χ := by
  subst s
  rfl

set_option maxHeartbeats 2500000 in
private theorem primitiveTag_changeLevel {r q : ℕ} [NeZero q] (h : r ∣ q)
    (ψ : DirichletCharacter ℂ r) (hp : ψ.IsPrimitive) :
    primitiveTag (changeLevel h ψ) = (⟨r,ψ⟩ : Σ s : ℕ, DirichletCharacter ℂ s) := by
  let χ := changeLevel h ψ
  have hc : χ.conductor = r := (conductor_changeLevel ψ h).trans hp
  change (⟨χ.conductor,χ.primitiveCharacter⟩ : Σ s : ℕ, DirichletCharacter ℂ s) = ⟨r,ψ⟩
  refine Sigma.ext hc ?_
  have hh : cast (congrArg (DirichletCharacter ℂ) hc) χ.primitiveCharacter = ψ := by
    apply changeLevel_injective (R := ℂ) h
    calc
      _ = changeLevel χ.conductor_dvd_level χ.primitiveCharacter :=
        changeLevel_cast hc χ.conductor_dvd_level h χ.primitiveCharacter
      _ = χ := changeLevel_primitiveCharacter χ
      _ = _ := rfl
  exact (cast_heq (congrArg (DirichletCharacter ℂ) hc) χ.primitiveCharacter).symm.trans (heq_of_eq hh)

set_option maxHeartbeats 2500000 in
theorem sum_by_conductor {A : Type*} [AddCommMonoid A] (q : ℕ) [NeZero q]
    (F : (r : ℕ) → DirichletCharacter ℂ r → A) :
    (∑ χ : DirichletCharacter ℂ q, F χ.conductor χ.primitiveCharacter) =
      ∑ r ∈ q.divisors, ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter
        (fun ψ => ψ.IsPrimitive), F r ψ := by
  classical
  let S := q.divisors.sigma fun r => (univ : Finset (DirichletCharacter ℂ r)).filter
    (fun ψ => ψ.IsPrimitive)
  have hsum : (∑ x ∈ S, F x.1 x.2) =
      ∑ r ∈ q.divisors, ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter
        (fun ψ => ψ.IsPrimitive), F r ψ := by
    simp only [S,Finset.sum_sigma]
  rw [← hsum]
  refine Finset.sum_bij (fun χ _ => primitiveTag χ) ?_ ?_ ?_ ?_
  · intro χ _
    exact Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, NeZero.ne q⟩,
      mem_filter.mpr ⟨mem_univ _, χ.primitiveCharacter_isPrimitive⟩⟩
  · intro χ _ ψ _ h
    exact primitiveTag_injective q h
  · rintro ⟨r,ψ⟩ hx
    obtain ⟨hr,hp⟩ := Finset.mem_sigma.mp hx
    let h := (Nat.mem_divisors.mp hr).1
    exact ⟨changeLevel h ψ,mem_univ _,primitiveTag_changeLevel h ψ (mem_filter.mp hp).2⟩
  · intro χ _
    rfl

set_option maxHeartbeats 2500000 in
theorem additiveWeight_eq_gauss {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a : ZMod q) :
    additiveWeight a χ = gaussSum χ⁻¹ (ZMod.stdAddChar.mulShift a) / (q.totient : ℂ) := by
  rw [weight_expansion]
  congr 1
  unfold gaussSum
  apply sum_congr rfl
  intro r _
  simp only [AddChar.mulShift_apply,starRingEnd_apply,MulChar.star_apply']
  rw [mul_comm]

set_option maxHeartbeats 2500000 in
theorem additiveWeight_unit_factor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (u : (ZMod q)ˣ) :
    additiveWeight (u : ZMod q) χ = additiveWeight 1 χ * χ (u : ZMod q) := by
  rw [additiveWeight_eq_gauss,additiveWeight_eq_gauss,gaussSum_mulShift_eq,inv_inv,
    AddChar.mulShift_one]
  ring

/- A conductor-sensitive Gauss bound applies with the original modulus totient. -/
set_option maxHeartbeats 2500000 in
theorem additiveWeight_sq_le_conductor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {a : ZMod q} (ha : IsUnit a)
    (hGauss : ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ ≤ Real.sqrt χ.conductor) :
    ‖additiveWeight a χ‖^2 ≤ (χ.conductor : ℝ) / (q.totient : ℝ)^2 := by
  obtain ⟨u,rfl⟩ := ha
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hnorm : ‖additiveWeight (u : ZMod q) χ‖ ≤
      Real.sqrt χ.conductor / (q.totient : ℝ) := calc
    _ = ‖additiveWeight 1 χ‖ * ‖χ (u : ZMod q)‖ := by
      rw [additiveWeight_unit_factor,norm_mul]
    _ ≤ ‖additiveWeight 1 χ‖ :=
      mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
    _ ≤ _ := by
      rw [additiveWeight_eq_gauss,AddChar.mulShift_one,norm_div,Complex.norm_natCast]
      exact div_le_div_of_nonneg_right hGauss hφ.le
  refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq ?_
  rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]

set_option maxHeartbeats 2500000 in
theorem sum_moduli_by_conductor {A : Type*} [AddCommMonoid A]
    (P : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 P)
    (F : ℕ → (r : ℕ) → DirichletCharacter ℂ r → A) :
    (∑ q ∈ S, ∑ χ : DirichletCharacter ℂ q, F q χ.conductor χ.primitiveCharacter) =
      ∑ r ∈ Finset.Icc 1 P, ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter
        (fun ψ => ψ.IsPrimitive), ∑ q ∈ S.filter (fun q => r ∣ q), F q r ψ := by
  classical
  let U (r : ℕ) := (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive)
  have hdiv (q : ℕ) (hq : q ∈ S) :
      q.divisors = (Finset.Icc 1 P).filter (fun r => r ∣ q) := by
    obtain ⟨hq1,hqP⟩ := Finset.mem_Icc.mp (hS hq)
    have hq0 : 0 < q := hq1
    ext r
    simp only [Nat.mem_divisors,Finset.mem_filter,Finset.mem_Icc]
    constructor
    · intro hr
      exact ⟨⟨Nat.pos_of_dvd_of_pos hr.1 hq0,(Nat.le_of_dvd hq0 hr.1).trans hqP⟩,hr.1⟩
    · intro hr
      exact ⟨hr.2,hq0.ne'⟩
  calc
    _ = ∑ q ∈ S, ∑ r ∈ Finset.Icc 1 P, if r ∣ q then ∑ ψ ∈ U r, F q r ψ else 0 := by
      apply sum_congr rfl
      intro q hq
      let _ : NeZero q := ⟨by
        have := (Finset.mem_Icc.mp (hS hq)).1
        omega⟩
      rw [sum_by_conductor q (F q),hdiv q hq,Finset.sum_filter]
    _ = ∑ r ∈ Finset.Icc 1 P, ∑ q ∈ S.filter (fun q => r ∣ q), ∑ ψ ∈ U r, F q r ψ := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_filter]
    _ = _ := by
      exact sum_congr rfl (fun r _ => Finset.sum_comm)

set_option maxHeartbeats 2500000 in
theorem weighted_moduli_energy_le (P : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 P)
    (F : (r : ℕ) → DirichletCharacter ℂ r → ℝ) (hF : ∀ r ψ, 0 ≤ F r ψ)
    (w : ℕ → ℕ → ℝ) (C : ℝ)
    (hw : ∀ r ∈ Finset.Icc 1 P, (∑ q ∈ S.filter (fun q => r ∣ q), w q r) ≤ C) :
    (∑ q ∈ S, ∑ χ : DirichletCharacter ℂ q,
      w q χ.conductor * F χ.conductor χ.primitiveCharacter) ≤
      C * (∑ r ∈ Finset.Icc 1 P,
        ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive), F r ψ) := by
  rw [sum_moduli_by_conductor P S hS (fun q r ψ => w q r * F r ψ)]
  simp only [Finset.mul_sum]
  apply sum_le_sum
  intro r hr
  apply sum_le_sum
  intro ψ _
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hw r hr) (hF r ψ)

/- The powers one and two give the denominator costs for the character energy
and the individually counted resonant centers, respectively. -/
set_option maxHeartbeats 2500000 in
theorem multiple_weight_le (P r j : ℕ) (hr : 0 < r) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 P) :
    (∑ q ∈ S.filter (fun q => r ∣ q),
      ((q : ℝ) / (q.totient : ℝ))^j * ((r : ℝ) / (q : ℝ))) ≤
      (4 * Real.log ((P+2 : ℕ) : ℝ))^j * (1 + Real.log (P : ℝ)) := by
  let C := (4 * Real.log ((P+2 : ℕ) : ℝ))^j
  let Q := S.filter (fun q => r ∣ q)
  have hC : 0 ≤ C := by
    have hP : (1 : ℝ) ≤ ((P+2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ P+2 by omega)
    exact pow_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hP)) j
  have hsub : Q ⊆ (Finset.Icc 1 P).image (fun k => r*k) := by
    intro q hq
    obtain ⟨hqS,hqdiv⟩ := mem_filter.mp hq
    obtain ⟨hq1,hqP⟩ := Finset.mem_Icc.mp (hS hqS)
    obtain ⟨k,rfl⟩ := hqdiv
    have hk : 1 ≤ k := by
      by_contra! hh
      have h0 : k = 0 := by omega
      simp [h0] at hq1
    exact mem_image.mpr ⟨k,Finset.mem_Icc.mpr ⟨hk,(Nat.le_mul_of_pos_left k hr).trans hqP⟩,rfl⟩
  have hinj : Function.Injective (fun k : ℕ => r*k) := fun _ _ h => mul_left_cancel₀ hr.ne' h
  change (∑ q ∈ Q, ((q : ℝ) / (q.totient : ℝ))^j * ((r : ℝ) / (q : ℝ))) ≤
    C * (1 + Real.log (P : ℝ))
  calc
    _ ≤ ∑ q ∈ Q, C * (((q/r : ℕ) : ℝ)⁻¹) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hqS,hqdiv⟩ := mem_filter.mp hq
      obtain ⟨hq1,hqP⟩ := Finset.mem_Icc.mp (hS hqS)
      have hratio := DeepThreeQuarters.totient_ratio_le_four_log q hq1
      have hlog : 4*Real.log ((q+2 : ℕ) : ℝ) ≤ 4*Real.log ((P+2 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hqP 2))
          (by norm_num)
      have hp : ((q : ℝ) / (q.totient : ℝ))^j ≤ C :=
        pow_le_pow_left₀ (by positivity) (hratio.trans hlog) j
      obtain ⟨k,rfl⟩ := hqdiv
      have hk : 0 < k := by
        by_contra! hh
        have h0 : k = 0 := by omega
        simp [h0] at hq1
      have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
      have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      have he : (r : ℝ) / ((r*k : ℕ) : ℝ) = (k : ℝ)⁻¹ := by
        push_cast
        field_simp [hrR,hkR]
      rw [he,Nat.mul_div_cancel_left k hr]
      exact mul_le_mul_of_nonneg_right hp (by positivity)
    _ ≤ ∑ q ∈ (Finset.Icc 1 P).image (fun k => r*k), C * (((q/r : ℕ) : ℝ)⁻¹) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = C * (harmonic P : ℝ) := by
      rw [Finset.sum_image hinj.injOn]
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
        Nat.mul_div_cancel_left _ hr, mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log P) hC

set_option maxHeartbeats 2500000 in
noncomputable def primitiveWindowCoefficient {r : ℕ} [NeZero r]
    (χ : DirichletCharacter ℂ r) (q a : ℕ) : ℂ :=
  if h : 0 < q ∧ r ∣ q then
    haveI : NeZero q := ⟨h.1.ne'⟩
    additiveWeight (a : ZMod q) (DirichletCharacter.changeLevel h.2 χ)
  else 0

set_option maxHeartbeats 2500000 in
theorem primitiveWindowCoefficient_of_dvd {r q : ℕ} [NeZero r] [NeZero q]
    (χ : DirichletCharacter ℂ r) (hd : r ∣ q) (a : ℕ) :
    primitiveWindowCoefficient χ q a =
      additiveWeight (a : ZMod q) (DirichletCharacter.changeLevel hd χ) := by
  unfold primitiveWindowCoefficient
  rw [dif_pos ⟨NeZero.pos q, hd⟩]

set_option maxHeartbeats 2500000 in
theorem primitiveWindowCoefficient_eq_zero_of_not_dvd {r : ℕ} [NeZero r]
    (χ : DirichletCharacter ℂ r) {q : ℕ} (h : ¬r ∣ q) (a : ℕ) :
    primitiveWindowCoefficient χ q a = 0 := by
  simp [primitiveWindowCoefficient, h]

set_option maxHeartbeats 2500000 in
theorem primitiveWindowCoefficient_sq_le {r q : ℕ} [NeZero r] [NeZero q]
    (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive) (hd : r ∣ q)
    {a : ℕ} (ha : a.Coprime q) :
    ‖primitiveWindowCoefficient χ q a‖^2 ≤ (r:ℝ)/(q.totient:ℝ)^2 := by
  have hr : (DirichletCharacter.changeLevel hd χ).conductor = r :=
    (χ.conductor_changeLevel hd).trans hχ
  have hGauss' : ‖gaussSum (DirichletCharacter.changeLevel hd χ)⁻¹ ZMod.stdAddChar‖ ≤
      Real.sqrt ((DirichletCharacter.changeLevel hd χ).conductor:ℝ) := by
    simpa only [DirichletCharacter.conductor_inv] using
      PacketFixedWindowGauss.norm_dirichlet_gauss_standard (DirichletCharacter.changeLevel hd χ)⁻¹
  rw [primitiveWindowCoefficient_of_dvd χ hd]
  simpa only [hr] using additiveWeight_sq_le_conductor
    (DirichletCharacter.changeLevel hd χ) ((ZMod.isUnit_iff_coprime a q).mpr ha) hGauss'

set_option maxHeartbeats 2500000 in
theorem square_sum_integral_le {ι κ : Type*}
    (modes : Finset ι) (arcs : Finset κ)
    (mask : κ → Set ℝ) (f : ι → κ → ℝ → ℂ)
    (hMask : ∀ a, MeasurableSet (mask a)) (hContinuous : ∀ i a, Continuous (f i a)) :
    (∫ t in (0 : ℝ)..1, ∑ a ∈ arcs, (mask a).indicator
      (fun u => ‖∑ i ∈ modes, f i a u‖ ^ 2) t) ≤
      (modes.card : ℝ) * ∑ i ∈ modes,
        ∫ t in (0 : ℝ)..1, ∑ a ∈ arcs, (mask a).indicator (fun u => ‖f i a u‖ ^ 2) t := by
  let modeTerm (i : ι) (a : κ) := (mask a).indicator (fun u => ‖f i a u‖ ^ 2)
  let summedTerm (a : κ) := (mask a).indicator (fun u => ‖∑ i ∈ modes, f i a u‖ ^ 2)
  have hMasked (a : κ) (g : ℝ → ℝ) (hg : Continuous g) :
      IntervalIntegrable ((mask a).indicator g) volume (0 : ℝ) 1 := by
    exact ⟨(hg.intervalIntegrable _ _).1.indicator (hMask a),
      (hg.intervalIntegrable _ _).2.indicator (hMask a)⟩
  have hModeTerm (i : ι) (a : κ) : IntervalIntegrable (modeTerm i a) volume (0 : ℝ) 1 := by
    unfold modeTerm
    exact hMasked a _ ((hContinuous i a).norm.pow 2)
  have hSummedTerm (a : κ) : IntervalIntegrable (summedTerm a) volume (0 : ℝ) 1 := by
    have h : Continuous (fun u => ∑ i ∈ modes, f i a u) := by
      fun_prop
    exact hMasked a _ (h.norm.pow 2)
  have hMode (i : ι) :
      IntervalIntegrable (fun t => ∑ a ∈ arcs, modeTerm i a t) volume (0 : ℝ) 1 := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum arcs (fun a _ => hModeTerm i a)
  have hSummed :
      IntervalIntegrable (fun t => ∑ a ∈ arcs, summedTerm a t) volume (0 : ℝ) 1 := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum arcs (fun a _ => hSummedTerm a)
  have hModes :
      IntervalIntegrable (fun t => ∑ i ∈ modes, ∑ a ∈ arcs, modeTerm i a t) volume (0 : ℝ) 1 := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum modes (fun i _ => hMode i)
  have hPoint (a : κ) (t : ℝ) :
      summedTerm a t ≤ (modes.card : ℝ) * ∑ i ∈ modes, modeTerm i a t := by
    by_cases ht : t ∈ mask a
    · simp only [summedTerm, modeTerm, Set.indicator_of_mem ht]
      calc
        _ ≤ (∑ i ∈ modes, ‖f i a t‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ ≤ _ := sq_sum_le_card_mul_sum_sq
    · simp [summedTerm, modeTerm, Set.indicator_of_notMem ht]
  change (∫ t in (0 : ℝ)..1, ∑ a ∈ arcs, summedTerm a t) ≤
    (modes.card : ℝ) * ∑ i ∈ modes, ∫ t in (0 : ℝ)..1, ∑ a ∈ arcs, modeTerm i a t
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, (modes.card : ℝ) * ∑ i ∈ modes, ∑ a ∈ arcs, modeTerm i a t := by
      apply intervalIntegral.integral_mono_on zero_le_one hSummed (hModes.const_mul _)
      intro t _
      calc
        _ ≤ ∑ a ∈ arcs, (modes.card : ℝ) * ∑ i ∈ modes, modeTerm i a t :=
          Finset.sum_le_sum fun a _ => hPoint a t
        _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ = _ := by rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum (fun i _ => hMode i)]

set_option maxHeartbeats 2500000 in
def bandEnergy (f : ℝ → ℂ) (R : ℝ) : ℝ := ∫ β in (-R)..R, ‖f β‖^2

set_option maxHeartbeats 2500000 in
theorem bandEnergy_nonneg (f : ℝ → ℂ) {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ bandEnergy f R :=
  intervalIntegral.integral_nonneg_of_forall (neg_le_self hR) (fun _ => sq_nonneg _)

set_option maxHeartbeats 2500000 in
private theorem norm_energy_of_columns {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (K : A → B → ℂ) (D : A → ℝ)
    (hK : ∀ r s : A, (∑ b : B, conj (K r b) * K s b) =
      if r = s then (D r : ℂ) else 0) (f : A → ℂ) :
    (∑ b : B, ‖∑ r : A, f r * K r b‖^2) =
      ∑ r : A, D r * ‖f r‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul']
  calc
    _ = ∑ b : B, ∑ r : A, ∑ s : A, conj (f r) * f s * (conj (K r b) * K s b) := by
      refine sum_congr rfl fun b _ => ?_
      simp only [map_sum, map_mul, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
      ring
    _ = ∑ r : A, ∑ s : A, conj (f r) * f s * (∑ b : B, conj (K r b) * K s b) := by
      rw [sum_comm]
      refine sum_congr rfl fun r _ => ?_
      rw [sum_comm]
      simp only [mul_sum]
    _ = _ := by
      refine sum_congr rfl fun r _ => ?_
      simp only [hK, mul_ite, mul_zero, sum_ite_eq]
      rw [if_pos (mem_univ r)] <;> ring

set_option maxHeartbeats 2500000 in
private theorem character_energy_identity {q : ℕ} [NeZero q] (f : DirichletCharacter ℂ q → ℂ) :
    (∑ a : (ZMod q)ˣ, ‖∑ χ : DirichletCharacter ℂ q, f χ * additiveWeight (a : ZMod q) χ‖^2) =
      ∑ χ : DirichletCharacter ℂ q, (q.totient : ℝ) * ‖f χ * additiveWeight 1 χ‖^2 := by
  have horth (χ ψ : DirichletCharacter ℂ q) :
      (∑ b : (ZMod q)ˣ, conj (χ (b : ZMod q)) * ψ (b : ZMod q)) =
      if χ = ψ then (q.totient : ℂ) else 0 := by
    have he (b : ZMod q) : conj (χ b) * ψ b = (χ⁻¹ * ψ) b := by
      rw [MulChar.mul_apply, ← MulChar.star_apply', starRingEnd_apply]
    simp_rw [he]
    have hs (θ : DirichletCharacter ℂ q) :
        (∑ a : (ZMod q)ˣ, θ (a : ZMod q)) = ∑ a : ZMod q, θ a := by
      apply Fintype.sum_of_injective Units.val Units.val_injective
      · intro a ha
        exact MulChar.map_nonunit _ (fun ⟨b, hb⟩ => ha ⟨b, hb⟩)
      · intro a
        rfl
    rw [hs]
    by_cases h : χ = ψ
    · subst ψ
      rw [inv_mul_cancel, ite_eq_left rfl, MulChar.sum_one_eq_card_units,
        ZMod.card_units_eq_totient]
    · rw [ite_eq_right h, MulChar.sum_eq_zero_of_ne_one]
      intro hh
      apply h
      rw [← mul_left_cancel_iff (a := χ⁻¹), hh, inv_mul_cancel]
  rw [← norm_energy_of_columns (fun χ (b : (ZMod q)ˣ) => χ (b : ZMod q))
    (fun _ => (q.totient : ℝ)) (by simpa only [Complex.ofReal_natCast] using horth)
    (fun χ => f χ * additiveWeight 1 χ)]
  simp_rw [additiveWeight_unit_factor, mul_assoc]

set_option maxHeartbeats 2500000 in
private theorem character_energy_le {q : ℕ} [NeZero q] (f : DirichletCharacter ℂ q → ℂ) :
    (∑ a : (ZMod q)ˣ, ‖∑ χ : DirichletCharacter ℂ q, f χ * additiveWeight (a : ZMod q) χ‖^2) ≤
      ∑ χ : DirichletCharacter ℂ q, (χ.conductor : ℝ) / q.totient * ‖f χ‖^2 := by
  rw [character_energy_identity]
  apply sum_le_sum
  intro χ _
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hg := PacketFixedWindowGauss.norm_dirichlet_gauss_standard χ⁻¹
  rw [conductor_inv] at hg
  have h := additiveWeight_sq_le_conductor χ (isUnit_one : IsUnit (1 : ZMod q)) hg
  rw [norm_mul, mul_pow]
  calc
    _ ≤ (q.totient : ℝ) * (‖f χ‖^2 * ((χ.conductor : ℝ) / (q.totient : ℝ)^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (sq_nonneg _)) hφ.le
    _ = _ := by field_simp [hφ.ne']

set_option maxHeartbeats 2500000 in
private theorem sum_reduced {q : ℕ} [NeZero q] (f : ℕ → ℝ) :
    (∑ a ∈ (range q).filter (fun a => a.Coprime q), f a) =
      ∑ a : (ZMod q)ˣ, f (a : ZMod q).val := by
  symm
  apply sum_bij (fun (u : (ZMod q)ˣ) _ => (u : ZMod q).val)
  · intro u _
    exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt (u : ZMod q)), ZMod.val_coe_unit_coprime u⟩
  · intro u _ v _ huv
    apply Units.ext
    simpa only [ZMod.natCast_zmod_val] using congrArg (fun x : ℕ => (x : ZMod q)) huv
  · intro r hr
    obtain ⟨hrange, hcop⟩ := mem_filter.mp hr
    let hu : IsUnit (r : ZMod q) := (ZMod.isUnit_iff_coprime r q).mpr hcop
    exact ⟨hu.unit, mem_univ _, by rw [IsUnit.unit_spec, ZMod.val_natCast_of_lt (mem_range.mp hrange)]⟩
  · intro u _
    rfl

set_option maxHeartbeats 2500000 in
def arcProfile (q a : ℕ) (F : (r : ℕ) → DirichletCharacter ℂ r → ℝ → ℂ)
    (β : ℝ) : ℂ :=
  if hq : q = 0 then 0 else
    letI : NeZero q := ⟨hq⟩
    ∑ χ : DirichletCharacter ℂ q,
      F χ.conductor χ.primitiveCharacter β * additiveWeight (a : ZMod q) χ

set_option maxHeartbeats 2500000 in
theorem arcProfile_continuous (q a : ℕ)
    (F : (r : ℕ) → DirichletCharacter ℂ r → ℝ → ℂ) (hF : ∀ r ψ, Continuous (F r ψ)) :
    Continuous (arcProfile q a F) := by
  unfold arcProfile
  by_cases hq : q = 0
  · simp only [dif_pos hq]
    exact continuous_const
  · haveI : NeZero q := ⟨hq⟩
    simp only [dif_neg hq]
    exact continuous_finsetSum _ (fun χ _ => (hF _ _).mul_const _)

set_option maxHeartbeats 2500000 in
private theorem arcProfile_closed_numerators_le (q : ℕ) (W : ℝ) (hW : 0 ≤ W) (F : (r : ℕ) → DirichletCharacter ℂ r → ℝ → ℂ) :
    (∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q),
      bandEnergy (arcProfile q a F) W) ≤
      2 * (∑ a ∈ (range q).filter (fun a => a.Coprime q),
        bandEnergy (arcProfile q a F) W) := by
  let f (a : ℕ) := bandEnergy (arcProfile q a F) W
  have hnonneg (a : ℕ) : 0 ≤ f a :=
    bandEnergy_nonneg _ hW
  have hcast : arcProfile q q F = arcProfile q 0 F := by
    funext β
    simp only [arcProfile, ZMod.natCast_self, Nat.cast_zero]
  simp only [f] at hnonneg
  change (∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q), f a) ≤
    2 * (∑ a ∈ (range q).filter (fun a => a.Coprime q), f a)
  rw [sum_filter, sum_range_succ, ← sum_filter]
  by_cases hq : q.Coprime q
  · have hq1 : q = 1 := by simpa only [Nat.Coprime, Nat.gcd_self] using hq
    have hfq : f q = f 0 := by simp only [f, hcast]
    rw [if_pos hq, hfq]
    have hm : 0 ∈ (range q).filter (fun a => a.Coprime q) := by simp [hq1]
    have hone : f 0 ≤ ∑ a ∈ (range q).filter (fun a => a.Coprime q), f a :=
      single_le_sum (fun a _ => hnonneg a) hm
    linarith only [hone]
  · rw [if_neg hq, add_zero]
    have hs : 0 ≤ ∑ a ∈ (range q).filter (fun a => a.Coprime q), f a :=
      sum_nonneg (fun a _ => hnonneg a)
    linarith only [hs]

set_option maxHeartbeats 2500000 in
private theorem reduced_band_le (q : ℕ) [NeZero q] (W : ℝ) (hW : 0 ≤ W)
    (F : (r : ℕ) → DirichletCharacter ℂ r → ℝ → ℂ) (hF : ∀ r ψ, Continuous (F r ψ)) :
    (∑ a ∈ (range q).filter (fun a => a.Coprime q),
      bandEnergy (arcProfile q a F) W) ≤
      ∑ χ : DirichletCharacter ℂ q, ((χ.conductor : ℝ)/q.totient) *
        bandEnergy (F χ.conductor χ.primitiveCharacter) W := by
  let R := W
  let A (a : (ZMod q)ˣ) (t : ℝ) := ‖arcProfile q (a : ZMod q).val F t‖^2
  let V (χ : DirichletCharacter ℂ q) (t : ℝ) :=
    ((χ.conductor : ℝ)/q.totient) * ‖F χ.conductor χ.primitiveCharacter t‖^2
  have hA (a : (ZMod q)ˣ) : IntervalIntegrable (A a) volume (-R) R :=
    ((arcProfile_continuous q (a : ZMod q).val F hF).norm.pow 2).intervalIntegrable _ _
  have hV (χ : DirichletCharacter ℂ q) : IntervalIntegrable (V χ) volume (-R) R :=
    (((hF χ.conductor χ.primitiveCharacter).norm.pow 2).const_mul _).intervalIntegrable _ _
  rw [sum_reduced]
  simp only [bandEnergy, ← intervalIntegral.integral_const_mul]
  change (∑ a : (ZMod q)ˣ, (∫ β in (-R)..R, A a β)) ≤
    ∑ χ : DirichletCharacter ℂ q, (∫ β in (-R)..R, V χ β)
  rw [← intervalIntegral.integral_finsetSum (fun a _ => hA a),
    ← intervalIntegral.integral_finsetSum (fun χ _ => hV χ)]
  have hR : 0 ≤ R := hW
  apply intervalIntegral.integral_mono_on (neg_le_self hR)
  · simpa only [sum_fn] using IntervalIntegrable.sum (univ : Finset ((ZMod q)ˣ)) (fun a _ => hA a)
  · simpa only [sum_fn] using IntervalIntegrable.sum (univ : Finset (DirichletCharacter ℂ q))
      (fun χ _ => hV χ)
  · intro β _
    have he (a : (ZMod q)ˣ) : arcProfile q (a : ZMod q).val F β =
        ∑ χ : DirichletCharacter ℂ q, F χ.conductor χ.primitiveCharacter β *
          additiveWeight (a : ZMod q) χ := by
      simp only [arcProfile, dif_neg (NeZero.ne q), ZMod.natCast_zmod_val]
    simpa only [A,V,he] using character_energy_le (fun χ => F χ.conductor χ.primitiveCharacter β)

set_option maxHeartbeats 2500000 in
def modulusCost (P : ℕ) : ℝ := (4 * Real.log ((P+2 : ℕ) : ℝ)) * (1 + Real.log (P : ℝ))

set_option maxHeartbeats 2500000 in
def closedNumerators (q : ℕ) : Finset ℕ :=
  (range (q + 1)).filter fun a => a.Coprime q

set_option maxHeartbeats 2500000 in
def strictPacket (L : ℕ) : Set ℝ :=
  {t | (1/2 : ℝ) < (∑ j ∈ range L, Real.cos (2 * Real.pi * (2 : ℝ)^(j+1) * t)) / (L : ℝ)}

set_option maxHeartbeats 2500000 in
theorem strictPacket_measurable (L : ℕ) : MeasurableSet (strictPacket L) := by
  unfold strictPacket
  refine measurableSet_lt measurable_const (Continuous.measurable ?_)
  refine (continuous_finsetSum _ (fun _ _ => ?_)).div_const _
  fun_prop

set_option maxHeartbeats 2500000 in
def affineNumerators (L q : ℕ) (β : ℝ) : Finset ℕ :=
  (closedNumerators q).filter fun a => (a : ℝ) / q + β ∈ strictPacket L

set_option maxHeartbeats 2500000 in
def shiftedMask (M : ℕ → ℕ → Set ℝ) (q a : ℕ) : Set ℝ :=
  (fun β : ℝ => β + (a : ℝ) / q) ⁻¹' M q a

set_option maxHeartbeats 2500000 in
def maskedEnergy (Q : Finset ℕ) (M : ℕ → ℕ → Set ℝ)
    (F : ℕ → ℕ → ℝ → ℂ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∑ q ∈ Q, ∑ a ∈ closedNumerators q,
    (M q a).indicator (fun u => ‖F q a (u - (a : ℝ) / q)‖^2) t

set_option maxHeartbeats 2500000 in
private theorem intervalIntegrable_indicator {g : ℝ → ℝ} (hg : Continuous g)
    {M : Set ℝ} (hM : MeasurableSet M) (a b : ℝ) :
    IntervalIntegrable (M.indicator g) volume a b := by
  have h := hg.intervalIntegrable (μ := volume) a b
  exact ⟨h.1.indicator hM, h.2.indicator hM⟩

set_option maxHeartbeats 2500000 in
private theorem shiftedMask_measurable (M : ℕ → ℕ → Set ℝ) (q a : ℕ)
    (hM : MeasurableSet (M q a)) : MeasurableSet (shiftedMask M q a) :=
  hM.preimage (measurable_id.add measurable_const)

set_option maxHeartbeats 2500000 in
private theorem shifted_indicator_integral_le (M : ℕ → ℕ → Set ℝ) (q a : ℕ) (W : ℝ)
    (hW : 0 ≤ W) (hM : MeasurableSet (M q a))
    (hSupp : ∀ t ∈ M q a, |t - (a : ℝ) / q| ≤ W)
    (f : ℝ → ℂ) (hf : Continuous f) :
    (∫ t in (0 : ℝ)..1, (M q a).indicator (fun u => ‖f (u - (a : ℝ) / q)‖^2) t) ≤
    ∫ β in (-W)..W, (shiftedMask M q a).indicator (fun u => ‖f u‖^2) β := by
  let c := (a : ℝ) / q
  let G (u : ℝ) := (shiftedMask M q a).indicator (fun v => ‖f v‖^2) u
  have hG (t : ℝ) : (M q a).indicator (fun u => ‖f (u-c)‖^2) t = G (t-c) := by
    have hm : t-c ∈ shiftedMask M q a ↔ t ∈ M q a := by
      change t-c+c ∈ M q a ↔ t ∈ M q a
      rw [sub_add_cancel]
    by_cases ht : t ∈ M q a
    · simp only [G, Set.indicator_of_mem ht, Set.indicator_of_mem (hm.mpr ht)]
    · have hnot : t-c ∉ shiftedMask M q a := fun h => ht (hm.mp h)
      simp only [G, Set.indicator_of_notMem ht, Set.indicator_of_notMem hnot]
  change (∫ t in (0 : ℝ)..1, (M q a).indicator (fun u => ‖f (u-c)‖^2) t) ≤ _
  simp_rw [hG]
  rw [intervalIntegral.integral_comp_sub_right]
  have hc : (0 : ℝ)-c ≤ 1-c := sub_le_sub_right zero_le_one c
  have hOffset := shiftedMask_measurable M q a hM
  rw [intervalIntegral.integral_of_le hc, intervalIntegral.integral_of_le (neg_le_self hW)]
  simp only [G, setIntegral_indicator hOffset]
  have hSubset :
      Set.Ioc ((0 : ℝ)-c) (1-c) ∩ shiftedMask M q a ⊆ Set.Icc (-W) W ∩ shiftedMask M q a := by
    intro β hβ
    have ht : β+c ∈ M q a := hβ.2
    have hab := hSupp (β+c) ht
    change |β+c-c| ≤ W at hab
    rw [add_sub_cancel_right] at hab
    exact ⟨abs_le.mp hab, hβ.2⟩
  calc
    _ ≤ ∫ β in Set.Icc (-W) W ∩ shiftedMask M q a, ‖f β‖^2 :=
      setIntegral_mono_set ((hf.norm.pow 2).integrableOn_Icc.mono_set Set.inter_subset_left)
        (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
        (Filter.Eventually.of_forall hSubset)
    _ = _ := by
      rw [← setIntegral_indicator hOffset, integral_Icc_eq_integral_Ioc, setIntegral_indicator hOffset]

set_option maxHeartbeats 2500000 in
theorem maskedEnergy_le_offsetEnergy (Q : Finset ℕ) (M : ℕ → ℕ → Set ℝ) (W : ℝ)
    (hW : 0 ≤ W) (hM : ∀ q a, MeasurableSet (M q a))
    (hSupp : ∀ q ∈ Q, ∀ a ∈ closedNumerators q, ∀ t ∈ M q a, |t - (a : ℝ) / q| ≤ W)
    (F : ℕ → ℕ → ℝ → ℂ) (hF : ∀ q a, Continuous (F q a)) :
    maskedEnergy Q M F ≤ ∫ β in (-W)..W, ∑ q ∈ Q, ∑ a ∈ closedNumerators q,
      (shiftedMask M q a).indicator (fun u => ‖F q a u‖^2) β := by
  let physical (q a : ℕ) (t : ℝ) := (M q a).indicator
    (fun u => ‖F q a (u - (a : ℝ)/q)‖^2) t
  let shifted (q a : ℕ) := (shiftedMask M q a).indicator (fun u => ‖F q a u‖^2)
  have hi (q a : ℕ) : IntervalIntegrable (physical q a) volume 0 1 :=
    intervalIntegrable_indicator (((hF q a).comp (continuous_id.sub continuous_const)).norm.pow 2)
      (hM q a) 0 1
  have hj (q a : ℕ) : IntervalIntegrable (shifted q a) volume (-W) W :=
    intervalIntegrable_indicator ((hF q a).norm.pow 2) (shiftedMask_measurable M q a (hM q a)) _ _
  have hi' (q : ℕ) : IntervalIntegrable (fun t => ∑ a ∈ closedNumerators q, physical q a t) volume 0 1 := by
    simpa only [sum_fn] using IntervalIntegrable.sum (closedNumerators q) (fun a _ => hi q a)
  have hj' (q : ℕ) : IntervalIntegrable (fun t => ∑ a ∈ closedNumerators q, shifted q a t) volume (-W) W := by
    simpa only [sum_fn] using IntervalIntegrable.sum (closedNumerators q) (fun a _ => hj q a)
  change (∫ t in (0 : ℝ)..1, ∑ q ∈ Q, ∑ a ∈ closedNumerators q, physical q a t) ≤
    ∫ β in (-W)..W, ∑ q ∈ Q, ∑ a ∈ closedNumerators q, shifted q a β
  rw [intervalIntegral.integral_finsetSum (fun q _ => hi' q),
    intervalIntegral.integral_finsetSum (fun q _ => hj' q)]
  apply sum_le_sum
  intro q hq
  rw [intervalIntegral.integral_finsetSum (fun a _ => hi q a),
    intervalIntegral.integral_finsetSum (fun a _ => hj q a)]
  exact sum_le_sum fun a ha => shifted_indicator_integral_le M q a W hW (hM q a)
    (hSupp q hq a ha) (F q a) (hF q a)

set_option maxHeartbeats 2500000 in
private theorem shifted_indicator_le_self (M : ℕ → ℕ → Set ℝ) {q a : ℕ}
    (f : ℝ → ℂ) (t : ℝ) :
    (shiftedMask M q a).indicator (fun u => ‖f u‖^2) t ≤ ‖f t‖^2 := by
  by_cases ht : t ∈ shiftedMask M q a
  · rw [Set.indicator_of_mem ht]
  · rw [Set.indicator_of_notMem ht]
    exact sq_nonneg _

set_option maxHeartbeats 2500000 in
theorem inducing_conductor_weight_le (P r : ℕ) (hr : 0 < r) (Q : Finset ℕ)
    (hQ : Q ⊆ Icc 1 P) :
    (∑ q ∈ Q.filter (fun q => r ∣ q), (r : ℝ) / q.totient) ≤ modulusCost P := by
  have he (q : ℕ) (hq : q ∈ Q.filter (fun q => r ∣ q)) :
      (r : ℝ)/q.totient = ((q : ℝ)/(q.totient : ℝ))^1 * ((r : ℝ)/q) := by
    have hq0 : 0 < q := (mem_Icc.mp (hQ (mem_filter.mp hq).1)).1
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq0.ne'
    have hφ : (q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq0).ne'
    field_simp [hqR, hφ] <;> ring
  rw [sum_congr rfl he]
  exact (multiple_weight_le P r 1 hr Q hQ).trans_eq (by simp [modulusCost])

set_option maxHeartbeats 800000 in
theorem primitive_residual_energy_le (P : ℕ) (Q : Finset ℕ) (hQ : Q ⊆ Icc 1 P)
    (M : ℕ → ℕ → Set ℝ) (W : ℝ) (hW : 0 ≤ W) (hM : ∀ q a, MeasurableSet (M q a))
    (hSupp : ∀ q ∈ Q, ∀ a ∈ closedNumerators q, ∀ t ∈ M q a, |t - (a : ℝ)/q| ≤ W)
    (F : (r : ℕ) → DirichletCharacter ℂ r → ℝ → ℂ) (hF : ∀ r ψ, Continuous (F r ψ)) :
    maskedEnergy Q M (fun q a => arcProfile q a F) ≤
      2 * modulusCost P *
        (∑ r ∈ Icc 1 P, ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter
          (fun ψ => ψ.IsPrimitive), bandEnergy (F r ψ) W) := by
  let f (q a : ℕ) := arcProfile q a F
  have hf (q a : ℕ) : Continuous (f q a) := arcProfile_continuous q a F hF
  let g (q a : ℕ) := (shiftedMask M q a).indicator (fun u => ‖f q a u‖^2)
  let b (q a : ℕ) (t : ℝ) := ‖f q a t‖^2
  have hgi (q a : ℕ) : IntervalIntegrable (g q a) volume (-W) W :=
    intervalIntegrable_indicator ((hf q a).norm.pow 2) (shiftedMask_measurable M q a (hM q a)) _ _
  have hbi (q a : ℕ) : IntervalIntegrable (b q a) volume (-W) W :=
    ((hf q a).norm.pow 2).intervalIntegrable _ _
  have hg' (q : ℕ) : IntervalIntegrable (fun t => ∑ a ∈ closedNumerators q, g q a t) volume (-W) W := by
    simpa only [sum_fn] using IntervalIntegrable.sum (closedNumerators q) (fun a _ => hgi q a)
  have hb' (q : ℕ) : IntervalIntegrable (fun t => ∑ a ∈ closedNumerators q, b q a t) volume (-W) W := by
    simpa only [sum_fn] using IntervalIntegrable.sum (closedNumerators q) (fun a _ => hbi q a)
  calc
    _ ≤ ∫ t in (-W)..W, ∑ q ∈ Q, ∑ a ∈ closedNumerators q, g q a t :=
      maskedEnergy_le_offsetEnergy Q M W hW hM hSupp f hf
    _ ≤ ∫ t in (-W)..W, ∑ q ∈ Q, ∑ a ∈ closedNumerators q, b q a t := by
      apply intervalIntegral.integral_mono_on (neg_le_self hW)
      · simpa only [sum_fn] using IntervalIntegrable.sum Q (fun q _ => hg' q)
      · simpa only [sum_fn] using IntervalIntegrable.sum Q (fun q _ => hb' q)
      · intro t _
        exact sum_le_sum fun q _ => sum_le_sum fun a _ => shifted_indicator_le_self M (f q a) t
    _ = ∑ q ∈ Q, ∑ a ∈ closedNumerators q, bandEnergy (f q a) W := by
      rw [intervalIntegral.integral_finsetSum (fun q _ => hb' q)]
      exact sum_congr rfl (fun q _ => intervalIntegral.integral_finsetSum (fun a _ => hbi q a))
    _ ≤ ∑ q ∈ Q, 2 * ∑ χ : DirichletCharacter ℂ q, ((χ.conductor : ℝ)/q.totient) *
          bandEnergy (F χ.conductor χ.primitiveCharacter) W := by
      apply sum_le_sum
      intro q hq
      letI : NeZero q := ⟨(show 0 < q from (mem_Icc.mp (hQ hq)).1).ne'⟩
      exact (arcProfile_closed_numerators_le q W hW F).trans
        (mul_le_mul_of_nonneg_left (reduced_band_le q W hW F hF) (by norm_num))
    _ ≤ _ := by
      rw [← mul_sum, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact weighted_moduli_energy_le P Q hQ
        (fun r ψ => bandEnergy (F r ψ) W) (fun r ψ => bandEnergy_nonneg _ hW)
        (fun q r => (r : ℝ)/q.totient) (modulusCost P)
        (fun r hr => inducing_conductor_weight_le P r (mem_Icc.mp hr).1 Q hQ)

set_option maxHeartbeats 2500000 in
def packetLength (n : ℕ) : ℕ := max 1 (Nat.log 2 n / 2)

set_option maxHeartbeats 2500000 in
def binaryLog (n : ℕ) : ℕ := Nat.log 2 (n+2)

set_option maxHeartbeats 2500000 in
theorem binaryLog_pos (n : ℕ) : 0 < binaryLog n :=
  Nat.log_pos (by decide) (by omega)

set_option maxHeartbeats 2500000 in
private theorem affine_block_length {n q : ℕ} (hq : 0 < q) (hq2 : q^2 ≤ n) :
    8*(Nat.log 2 (poleOddPart q)/10) ≤ packetLength n := by
  have hlogQ : 2 * Nat.log 2 q ≤ Nat.log 2 n := by
    apply Nat.le_log_of_pow_le (by decide)
    rw [Nat.mul_comm, pow_mul]
    exact (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hq.ne') _).trans hq2
  have hlogD : Nat.log 2 (poleOddPart q) ≤ Nat.log 2 q :=
    Nat.log_mono_right (Nat.le_of_dvd hq (poleOddPart_dvd q))
  have hL : Nat.log 2 n / 2 ≤ packetLength n := le_max_right ..
  omega

set_option maxHeartbeats 2500000 in
theorem affineNumerators_card_le (n q : ℕ) (β : ℝ) (hq : 1 < q) (hq2 : q^2 ≤ n) :
    ((affineNumerators (packetLength n) q β).card : ℝ) ≤
      oddGridConstant * (q : ℝ) * (poleOddPart q : ℝ)^(-oddGridExponent) := by
  apply PacketShiftedRieszGrid.reduced_numerator_card_le_strict_packet q (poleOddPart q)
    (packetLength n) β hq (show 0 < packetLength n from Nat.zero_lt_one.trans_le (le_max_left 1 _)) _
    (poleOddPart_dvd q)
    (poleOddPart_odd (by omega)) _ (affine_block_length (by omega) hq2)
  intro a ha
  obtain ⟨haN, haR⟩ := mem_filter.mp ha
  obtain ⟨haq, hac⟩ := mem_filter.mp haN
  exact ⟨Nat.lt_succ_iff.mp (mem_range.mp haq), hac, haR⟩

set_option maxHeartbeats 2500000 in
theorem affine_mode_weight_le (n P r A B : ℕ) (Q : Finset ℕ) (hQ : Q ⊆ Icc 1 P)
    (hCap : P^2 ≤ n) (hr : 0 < r) (hB : 640*(A+3) ≤ B)
    (hOdd : ∀ q ∈ Q, binaryLog n ^ B < poleOddPart q) (β : ℝ) :
    (∑ q ∈ Q.filter (fun q => r ∣ q), ((affineNumerators (packetLength n) q β).card : ℝ) *
        (r : ℝ) / (q.totient : ℝ)^2) ≤
      27 * oddGridConstant / (binaryLog n : ℝ)^A := by
  let S := Q.filter (fun q => r ∣ q)
  let V (q : ℕ) := ((affineNumerators (packetLength n) q β).card : ℝ)
  let u := binaryLog n
  let C := oddGridConstant / (u : ℝ)^(A+3)
  have hC : 0 ≤ C := div_nonneg oddGridConstant_pos.le (by positivity)
  have hprelim : (∑ q ∈ S, V q * (r : ℝ)/(q.totient : ℝ)^2) ≤
      C * (((Nat.log 2 P : ℝ)+1)^2*((Nat.log 2 P : ℝ)+2)) := by
    refine weighted_rational_grid_le hr S ?_ V C hC ?_
    · intro q hq
      obtain ⟨hqQ, hrq⟩ := mem_filter.mp hq
      obtain ⟨hq₀, hqP⟩ := mem_Icc.mp (hQ hqQ)
      exact ⟨hq₀, hqP, hrq⟩
    · intro q hq
      have hqQ := (mem_filter.mp hq).1
      obtain ⟨hq₀,hqP⟩ := mem_Icc.mp (hQ hqQ)
      have hodd := hOdd q hqQ
      have huB : 1 ≤ u^B := Nat.one_le_pow _ _ (binaryLog_pos n)
      have hq' : 1 < q := (huB.trans_lt hodd).trans_le (Nat.le_of_dvd hq₀ (poleOddPart_dvd q))
      have hq2 : q^2 ≤ n := (Nat.pow_le_pow_left hqP _).trans hCap
      calc
        V q ≤ _ := affineNumerators_card_le n q β hq' hq2
        _ ≤ (oddGridConstant*(q : ℝ)) * (1/(u : ℝ)^(A+3)) :=
          mul_le_mul_of_nonneg_left (oddGrid_decay_le_inv_nat_pow (binaryLog_pos n) hodd hB)
            (mul_nonneg oddGridConstant_pos.le (Nat.cast_nonneg _))
        _ = C*(q : ℝ) := by dsimp only [C]; ring
  have hP : P ≤ n := calc
    P ≤ P^2 := by
      by_cases h0 : P = 0
      · simp [h0]
      · have hP1 : 1 ≤ P := by omega
        calc
          P = P*1 := by simp
          _ ≤ P*P := Nat.mul_le_mul_left _ hP1
          _ = P^2 := (pow_two _).symm
    _ ≤ n := hCap
  have hlog : (Nat.log 2 P : ℝ) ≤ (u : ℝ) := by
    exact_mod_cast Nat.log_mono_right (hP.trans (Nat.le_add_right n 2))
  have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast binaryLog_pos n
  have huR : (0 : ℝ) < u := by exact_mod_cast binaryLog_pos n
  apply hprelim.trans
  calc
    _ ≤ C*((3*(u : ℝ))^2 * (3*(u : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ hC
      apply mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith only [hlog,hu1]) 2)
        (by linarith only [hlog,hu1]) (by positivity) (by positivity)
    _ = _ := by
      change C*((3*(u : ℝ))^2 * (3*(u : ℝ))) = 27*oddGridConstant/(u : ℝ)^A
      dsimp only [C]
      rw [pow_add]
      field_simp
      ring

set_option maxHeartbeats 2500000 in
private theorem shifted_mode_numerator_sum_le (n q r : ℕ) (β : ℝ)
    (M : ℕ → ℕ → Set ℝ)
    (hPacket : ∀ a ∈ closedNumerators q, M q a ⊆ strictPacket (packetLength n))
    (c : ℕ → ℂ) (hc : ∀ a ∈ closedNumerators q, ‖c a‖^2 ≤ (r : ℝ)/(q.totient : ℝ)^2)
    (f : ℝ → ℂ) :
    (∑ a ∈ closedNumerators q,
      (shiftedMask M q a).indicator (fun u => ‖c a * f u‖^2) β) ≤
    (((affineNumerators (packetLength n) q β).card : ℝ) * (r : ℝ) / (q.totient : ℝ)^2) *
      ‖f β‖^2 := by
  let bound := ((r : ℝ)/(q.totient : ℝ)^2) * ‖f β‖^2
  have hb : 0 ≤ bound := by dsimp [bound]; positivity
  calc
    _ ≤ ∑ a ∈ closedNumerators q,
        if (a : ℝ)/q+β ∈ strictPacket (packetLength n) then bound else 0 := by
      apply sum_le_sum
      intro a ha
      by_cases hs : β ∈ shiftedMask M q a
      · have hm : β+(a : ℝ)/q ∈ M q a := hs
        have ht : (a : ℝ)/q+β ∈ strictPacket (packetLength n) := by
          simpa only [add_comm β] using hPacket a ha hm
        rw [Set.indicator_of_mem hs, if_pos ht, norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (hc a ha) (sq_nonneg _)
      · rw [Set.indicator_of_notMem hs]
        split
        · exact hb
        · exact le_rfl
    _ = ((affineNumerators (packetLength n) q β).card : ℝ) * bound := by
      rw [← sum_filter]
      simp only [affineNumerators, sum_const, nsmul_eq_mul]
    _ = _ := by dsimp [bound]; ring

set_option maxHeartbeats 800000 in
theorem near_mode_energy_le (n P r A B : ℕ) (Q : Finset ℕ) (hQ : Q ⊆ Icc 1 P)
    (hCap : P^2 ≤ n) (hr : 0 < r) (hB : 640*(A+3) ≤ B)
    (hOdd : ∀ q ∈ Q, binaryLog n ^ B < poleOddPart q)
    (M : ℕ → ℕ → Set ℝ) (W : ℝ) (hW : 0 ≤ W) (hM : ∀ q a, MeasurableSet (M q a))
    (hSupp : ∀ q ∈ Q, ∀ a ∈ closedNumerators q, ∀ t ∈ M q a, |t - (a : ℝ) / q| ≤ W)
    (hPacket : ∀ q ∈ Q, ∀ a ∈ closedNumerators q, M q a ⊆ strictPacket (packetLength n))
    (c : ℕ → ℕ → ℂ)
    (hZero : ∀ q ∈ Q, ¬r ∣ q → ∀ a ∈ closedNumerators q, c q a = 0)
    (hCoeff : ∀ q ∈ Q, r ∣ q → ∀ a ∈ closedNumerators q,
      ‖c q a‖^2 ≤ (r : ℝ)/(q.totient : ℝ)^2)
    (f : ℝ → ℂ) (hf : Continuous f) :
    maskedEnergy Q M (fun q a β => c q a * f β) ≤
      (27 * oddGridConstant / (binaryLog n : ℝ)^A) * bandEnergy f W := by
  let F (q a : ℕ) (β : ℝ) := c q a * f β
  have hF (q a : ℕ) : Continuous (F q a) := hf.const_mul _
  let g (q a : ℕ) := (shiftedMask M q a).indicator (fun u => ‖F q a u‖^2)
  have hgi (q a : ℕ) : IntervalIntegrable (g q a) volume (-W) W :=
    intervalIntegrable_indicator ((hF q a).norm.pow 2) (shiftedMask_measurable M q a (hM q a)) _ _
  have hg' (q : ℕ) : IntervalIntegrable (fun t => ∑ a ∈ closedNumerators q, g q a t) volume (-W) W := by
    simpa only [sum_fn] using IntervalIntegrable.sum (closedNumerators q) (fun a _ => hgi q a)
  let K := 27 * oddGridConstant / (binaryLog n : ℝ)^A
  have hpt (t : ℝ) : (∑ q ∈ Q, ∑ a ∈ closedNumerators q, g q a t) ≤ K * ‖f t‖^2 := by
    let V q := ((affineNumerators (packetLength n) q t).card : ℝ) * (r : ℝ)/(q.totient : ℝ)^2
    calc
      _ ≤ ∑ q ∈ Q, if r ∣ q then V q * ‖f t‖^2 else 0 := by
        apply sum_le_sum
        intro q hq
        by_cases hd : r ∣ q
        · rw [if_pos hd]
          exact shifted_mode_numerator_sum_le n q r t M (hPacket q hq) (c q) (hCoeff q hq hd) f
        · rw [if_neg hd]
          have hzero (a : ℕ) (ha : a ∈ closedNumerators q) : g q a t = 0 := by
            simp [g, F, hZero q hq hd a ha]
          exact (sum_eq_zero hzero).le
      _ = (∑ q ∈ Q.filter (fun q => r ∣ q), V q) * ‖f t‖^2 := by
        rw [← sum_filter, sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (affine_mode_weight_le n P r A B Q hQ hCap hr hB hOdd t)
        (sq_nonneg _)
  calc
    _ ≤ ∫ t in (-W)..W, ∑ q ∈ Q, ∑ a ∈ closedNumerators q, g q a t :=
      maskedEnergy_le_offsetEnergy Q M W hW hM hSupp F hF
    _ ≤ ∫ t in (-W)..W, K * ‖f t‖^2 := by
      apply intervalIntegral.integral_mono_on (neg_le_self hW)
      · simpa only [sum_fn] using IntervalIntegrable.sum Q (fun q _ => hg' q)
      · exact ((hf.norm.pow 2).const_mul K).intervalIntegrable _ _
      · exact fun t _ => hpt t
    _ = _ := intervalIntegral.integral_const_mul _ _

set_option maxHeartbeats 2500000 in
theorem primitive_near_mode_energy_le (n P A B : ℕ) (Q : Finset ℕ) (hQ : Q ⊆ Icc 1 P)
    (hCap : P^2 ≤ n) (hB : 640*(A+3) ≤ B)
    (hOdd : ∀ q ∈ Q, binaryLog n ^ B < poleOddPart q)
    (M : ℕ → ℕ → Set ℝ) (W : ℝ) (hW : 0 ≤ W) (hM : ∀ q a, MeasurableSet (M q a))
    (hSupp : ∀ q ∈ Q, ∀ a ∈ closedNumerators q, ∀ t ∈ M q a, |t - (a : ℝ) / q| ≤ W)
    (hPacket : ∀ q ∈ Q, ∀ a ∈ closedNumerators q, M q a ⊆ strictPacket (packetLength n))
    {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive)
    (f : ℝ → ℂ) (hf : Continuous f) :
    maskedEnergy Q M (fun q a β => primitiveWindowCoefficient χ q a * f β) ≤
      (27 * oddGridConstant / (binaryLog n : ℝ)^A) * bandEnergy f W := by
  refine near_mode_energy_le n P r A B Q hQ hCap (NeZero.pos r) hB hOdd M W hW hM hSupp hPacket
    (primitiveWindowCoefficient χ) (fun _ _ hd a _ => primitiveWindowCoefficient_eq_zero_of_not_dvd χ hd a)
    ?_ f hf
  intro q hq hd a ha
  letI : NeZero q := ⟨(show 0 < q from (mem_Icc.mp (hQ hq)).1).ne'⟩
  exact primitiveWindowCoefficient_sq_le χ hχ hd (mem_filter.mp ha).2

set_option maxHeartbeats 2500000 in
theorem maskedEnergy_sum_le {ι : Type*} (modes : Finset ι) (Q : Finset ℕ)
    (M : ℕ → ℕ → Set ℝ) (hM : ∀ q a, MeasurableSet (M q a))
    (F : ι → ℕ → ℕ → ℝ → ℂ) (hF : ∀ i q a, Continuous (F i q a)) :
    maskedEnergy Q M (fun q a β => ∑ i ∈ modes, F i q a β) ≤
      (modes.card : ℝ) * ∑ i ∈ modes, maskedEnergy Q M (F i) := by
  let arcs := Q.sigma closedNumerators
  let g (i : ι) (a : Σ _q : ℕ, ℕ) (t : ℝ) :=
    F i a.1 a.2 (t-(a.2 : ℝ)/a.1)
  have hg (i : ι) (a : Σ _q : ℕ, ℕ) : Continuous (g i a) :=
    (hF i a.1 a.2).comp (continuous_id.sub continuous_const)
  have h := square_sum_integral_le modes arcs (fun a => M a.1 a.2) g
    (fun a => hM a.1 a.2) hg
  simpa only [maskedEnergy, arcs, sum_sigma, g] using h

set_option maxHeartbeats 2500000 in
theorem near_mode_sum_energy_le {ι : Type*} (modes : Finset ι) (n P A B : ℕ)
    (Q : Finset ℕ) (hQ : Q ⊆ Icc 1 P) (hCap : P^2 ≤ n) (hB : 640*(A+3) ≤ B)
    (hOdd : ∀ q ∈ Q, binaryLog n ^ B < poleOddPart q)
    (M : ℕ → ℕ → Set ℝ) (W : ℝ) (hW : 0 ≤ W) (hM : ∀ q a, MeasurableSet (M q a))
    (hSupp : ∀ q ∈ Q, ∀ a ∈ closedNumerators q, ∀ t ∈ M q a, |t - (a : ℝ) / q| ≤ W)
    (hPacket : ∀ q ∈ Q, ∀ a ∈ closedNumerators q, M q a ⊆ strictPacket (packetLength n))
    (r : ι → ℕ) (hr : ∀ i ∈ modes, 0 < r i)
    (c : ι → ℕ → ℕ → ℂ)
    (hZero : ∀ i ∈ modes, ∀ q ∈ Q, ¬ r i ∣ q → ∀ a ∈ closedNumerators q, c i q a = 0)
    (hCoeff : ∀ i ∈ modes, ∀ q ∈ Q, r i ∣ q → ∀ a ∈ closedNumerators q,
      ‖c i q a‖^2 ≤ (r i : ℝ)/(q.totient : ℝ)^2)
    (f : ι → ℝ → ℂ) (hf : ∀ i, Continuous (f i)) :
    maskedEnergy Q M (fun q a β => ∑ i ∈ modes, c i q a * f i β) ≤
      (modes.card : ℝ) * (27 * oddGridConstant / (binaryLog n : ℝ)^A) *
        ∑ i ∈ modes, bandEnergy (f i) W := by
  let F (i : ι) (q a : ℕ) (β : ℝ) := c i q a * f i β
  let K := 27 * oddGridConstant / (binaryLog n : ℝ)^A
  calc
    _ ≤ (modes.card : ℝ) * ∑ i ∈ modes, maskedEnergy Q M (F i) :=
      maskedEnergy_sum_le modes Q M hM F (fun i _ _ => (hf i).const_mul _)
    _ ≤ (modes.card : ℝ) * ∑ i ∈ modes, K * bandEnergy (f i) W := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact sum_le_sum fun i hi =>
        near_mode_energy_le n P (r i) A B Q hQ hCap (hr i hi) hB hOdd M W hW hM
          hSupp hPacket (c i) (hZero i hi) (hCoeff i hi) (f i) (hf i)
    _ = _ := by rw [← mul_sum, mul_assoc]

set_option maxHeartbeats 2500000 in
theorem poleOddPart_dvd_of_dvd {r q : ℕ} (h : r ∣ q) :
    poleOddPart r ∣ poleOddPart q := Nat.ordCompl_dvd_ordCompl_of_dvd h 2

set_option maxHeartbeats 2500000 in
theorem primitiveWindowCoefficient_eq_zero_of_smallOdd
    {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) (z : ℂ) (hz : regularizedL χ z = 0)
    {q u B : ℕ} (hq : 0 < q) (hOdd : poleOddPart q ≤ u^B)
    (hNo : poleOddPart r ≤ u^B → regularizedL χ z ≠ 0) (a : ℕ) :
    primitiveWindowCoefficient χ q a = 0 := by
  apply primitiveWindowCoefficient_eq_zero_of_not_dvd χ _ a
  intro hrq
  have hOddPos : 0 < poleOddPart q := by
    obtain ⟨m, hm⟩ := poleOddPart_odd hq
    omega
  have hROdd := (Nat.le_of_dvd hOddPos (poleOddPart_dvd_of_dvd hrq)).trans hOdd
  exact hNo hROdd hz

set_option maxHeartbeats 2500000 in
def primitiveModeCoefficient {ι : Type*} (r : ι → ℕ)
    (χ : (i : ι) → DirichletCharacter ℂ (r i)) (i : ι) (q a : ℕ) : ℂ :=
  if h : 0 < r i then
    letI : NeZero (r i) := ⟨h.ne'⟩
    primitiveWindowCoefficient (χ i) q a
  else 0

set_option maxHeartbeats 2500000 in
theorem maskedEnergy_eq_filter_of_zero (Q : Finset ℕ) (p : ℕ → Prop) [DecidablePred p]
    (M : ℕ → ℕ → Set ℝ) (F : ℕ → ℕ → ℝ → ℂ)
    (hZero : ∀ q ∈ Q, ¬ p q → ∀ a ∈ closedNumerators q, ∀ β, F q a β = 0) :
    maskedEnergy Q M F = maskedEnergy (Q.filter p) M F := by
  have h (t : ℝ) : (∑ q ∈ Q, ∑ a ∈ closedNumerators q,
      (M q a).indicator (fun u => ‖F q a (u - (a : ℝ) / q)‖^2) t) =
      ∑ q ∈ Q.filter p, ∑ a ∈ closedNumerators q,
        (M q a).indicator (fun u => ‖F q a (u - (a : ℝ) / q)‖^2) t := by
    rw [sum_filter]
    apply sum_congr rfl
    intro q hq
    by_cases hp : p q
    · rw [if_pos hp]
    · rw [if_neg hp]
      apply sum_eq_zero
      intro a ha
      simp [hZero q hq hp a ha]
  simp only [maskedEnergy, h]

set_option maxHeartbeats 2500000 in
theorem primitive_near_family_energy_le {ι : Type*} (modes : Finset ι) (n P A B : ℕ)
    (Q : Finset ℕ) (hQ : Q ⊆ Icc 1 P) (hCap : P^2 ≤ n) (hB : 640*(A+3) ≤ B)
    (M : ℕ → ℕ → Set ℝ) (W : ℝ) (hW : 0 ≤ W) (hM : ∀ q a, MeasurableSet (M q a))
    (hSupp : ∀ q ∈ Q, ∀ a ∈ closedNumerators q, ∀ t ∈ M q a, |t - (a : ℝ) / q| ≤ W)
    (hPacket : ∀ q ∈ Q, ∀ a ∈ closedNumerators q, M q a ⊆ strictPacket (packetLength n))
    (r : ι → ℕ) (hr : ∀ i ∈ modes, 0 < r i)
    (χ : (i : ι) → DirichletCharacter ℂ (r i)) (hχ : ∀ i ∈ modes, (χ i).IsPrimitive)
    (hSmall : ∀ q ∈ Q, poleOddPart q ≤ binaryLog n ^ B → ∀ i ∈ modes,
      ∀ a ∈ closedNumerators q, primitiveModeCoefficient r χ i q a = 0)
    (f : ι → ℝ → ℂ) (hf : ∀ i, Continuous (f i)) :
    maskedEnergy Q M (fun q a β => ∑ i ∈ modes, primitiveModeCoefficient r χ i q a * f i β) ≤
      (modes.card : ℝ) * (27 * oddGridConstant / (binaryLog n : ℝ)^A) *
        ∑ i ∈ modes, bandEnergy (f i) W := by
  let p (q : ℕ) := binaryLog n ^ B < poleOddPart q
  let S := Q.filter p
  let c := primitiveModeCoefficient r χ
  have hEq : maskedEnergy Q M (fun q a β => ∑ i ∈ modes, c i q a * f i β) =
      maskedEnergy S M (fun q a β => ∑ i ∈ modes, c i q a * f i β) := by
    apply maskedEnergy_eq_filter_of_zero
    intro q hq hp a ha β
    apply sum_eq_zero
    intro i hi
    have hz : c i q a = 0 := hSmall q hq (le_of_not_gt hp) i hi a ha
    rw [hz, zero_mul]
  change maskedEnergy Q M (fun q a β => ∑ i ∈ modes, c i q a * f i β) ≤ _
  rw [hEq]
  have hSQ : S ⊆ Q := filter_subset _ _
  refine near_mode_sum_energy_le modes n P A B S (hSQ.trans hQ) hCap hB
    (fun q hq => (mem_filter.mp hq).2) M W hW hM (fun q hq => hSupp q (hSQ hq))
    (fun q hq => hPacket q (hSQ hq)) r hr c ?_ ?_ f hf
  · intro i hi q hq hd a _
    letI : NeZero (r i) := ⟨(hr i hi).ne'⟩
    dsimp only [c, primitiveModeCoefficient]
    rw [dif_pos (hr i hi)]
    exact primitiveWindowCoefficient_eq_zero_of_not_dvd (χ i) hd a
  · intro i hi q hq hd a ha
    letI : NeZero (r i) := ⟨(hr i hi).ne'⟩
    letI : NeZero q := ⟨(show 0 < q from (mem_Icc.mp (hQ (hSQ hq))).1).ne'⟩
    dsimp only [c, primitiveModeCoefficient]
    rw [dif_pos (hr i hi)]
    exact primitiveWindowCoefficient_sq_le (χ i) (hχ i hi) hd (mem_filter.mp ha).2

set_option maxHeartbeats 2500000 in
theorem maskedEnergy_partition {κ : Type*} [DecidableEq κ]
    (Q : Finset ℕ) (bins : Finset κ) (index : ℕ → κ) (hIndex : ∀ q ∈ Q, index q ∈ bins)
    (M : ℕ → ℕ → Set ℝ) (hM : ∀ q a, MeasurableSet (M q a))
    (F : ℕ → ℕ → ℝ → ℂ) (hF : ∀ q a, Continuous (F q a)) :
    maskedEnergy Q M F =
      ∑ k ∈ bins, maskedEnergy (Q.filter (fun q => index q = k)) M F := by
  let g (q a : ℕ) (t : ℝ) := (M q a).indicator
    (fun u => ‖F q a (u - (a : ℝ)/q)‖^2) t
  let H (q : ℕ) (t : ℝ) := ∑ a ∈ closedNumerators q, g q a t
  have hi (q a : ℕ) : IntervalIntegrable (g q a) volume 0 1 :=
    intervalIntegrable_indicator (((hF q a).comp (continuous_id.sub continuous_const)).norm.pow 2)
      (hM q a) 0 1
  have hH (q : ℕ) : IntervalIntegrable (H q) volume 0 1 := by
    simpa only [H, sum_fn] using IntervalIntegrable.sum (closedNumerators q) (fun a _ => hi q a)
  have hj (k : κ) : IntervalIntegrable
      (fun t => ∑ q ∈ Q.filter (fun q => index q = k), H q t) volume 0 1 := by
    simpa only [sum_fn] using IntervalIntegrable.sum (Q.filter (fun q => index q = k)) (fun q _ => hH q)
  have he (t : ℝ) : (∑ q ∈ Q, H q t) =
      ∑ k ∈ bins, ∑ q ∈ Q.filter (fun q => index q = k), H q t :=
    (sum_fiberwise_of_maps_to hIndex (fun q => H q t)).symm
  change (∫ t in (0 : ℝ)..1, ∑ q ∈ Q, H q t) =
    ∑ k ∈ bins, ∫ t in (0 : ℝ)..1, ∑ q ∈ Q.filter (fun q => index q = k), H q t
  simp_rw [he]
  exact intervalIntegral.integral_finsetSum (fun k _ => hj k)

end PacketFixedWindowPhysical

end

end
end

section
open Filter Finset MeasureTheory
open scoped BigOperators Interval Topology

namespace PacketFixedWindowPole

noncomputable section

/- The union of closed reduced rational arcs with the prescribed radii. -/
set_option maxHeartbeats 2500000 in
def rationalArcs (Q : ℕ) (radius : ℕ → ℝ) : Set ℝ :=
  {t | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧
    |t - (a : ℝ) / q| ≤ radius q}

set_option maxHeartbeats 2500000 in
theorem rationalArcs_measurable (Q : ℕ) (radius : ℕ → ℝ) :
    MeasurableSet (rationalArcs Q radius) := by
  classical
  let Index := {i : ℕ × ℕ // 1 ≤ i.1 ∧ i.1 ≤ Q ∧ i.2 ≤ i.1 ∧ i.2.Coprime i.1}
  have hEq : rationalArcs Q radius = ⋃ i : Index,
      {t : ℝ | |t - (i.val.2 : ℝ) / (i.val.1 : ℝ)| ≤ radius i.val.1} := by
    ext t
    constructor
    · rintro ⟨q, a, hq, hQ, ha, hc, ht⟩
      exact Set.mem_iUnion.mpr ⟨⟨(q, a), hq, hQ, ha, hc⟩, ht⟩
    · intro ht
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ht
      exact ⟨i.val.1, i.val.2, i.property.1, i.property.2.1, i.property.2.2.1,
        i.property.2.2.2, hi⟩
  rw [hEq]
  exact MeasurableSet.iUnion fun _ =>
    (isClosed_le (continuous_abs.comp (continuous_id.sub continuous_const))
      continuous_const).measurableSet

set_option maxHeartbeats 2500000 in
def ordinaryArcs (n P : ℕ) : Set ℝ :=
  rationalArcs P (fun q => (P : ℝ) / ((q : ℝ) * (n : ℝ)))

set_option maxHeartbeats 2500000 in
theorem ordinaryArcs_measurable (n P : ℕ) : MeasurableSet (ordinaryArcs n P) :=
  rationalArcs_measurable _ _

set_option maxHeartbeats 2500000 in
def shortCap (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (3 / 10 : ℝ)⌋₊

set_option maxHeartbeats 2500000 in
def previousWideCap (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊

set_option maxHeartbeats 2500000 in
def shortRadius (n q : ℕ) : ℝ :=
  1 / (30 * max ((n : ℝ) ^ (7 / 20 : ℝ)) ((n : ℝ) ^ (1 / 5 : ℝ) * (q : ℝ)^2))

set_option maxHeartbeats 2500000 in
def shortArcCell (n q a : ℕ) : Set ℝ :=
  {t : ℝ | |t - (a : ℝ) / q| ≤ shortRadius n q}

set_option maxHeartbeats 2500000 in
theorem shortArcCell_measurable (n q a : ℕ) : MeasurableSet (shortArcCell n q a) := by
  unfold shortArcCell
  exact (isClosed_le (continuous_abs.comp (continuous_id.sub continuous_const))
    continuous_const).measurableSet

set_option maxHeartbeats 2500000 in
def shortArcs (n : ℕ) : Set ℝ := rationalArcs (shortCap n) (shortRadius n)

set_option maxHeartbeats 2500000 in
theorem shortArcs_measurable (n : ℕ) : MeasurableSet (shortArcs n) :=
  rationalArcs_measurable _ _

set_option maxHeartbeats 2500000 in
def poleCell (n q a : ℕ) : Set ℝ :=
  shortArcCell n q a \ ordinaryArcs n (previousWideCap n)

set_option maxHeartbeats 2500000 in
theorem poleCell_measurable (n q a : ℕ) : MeasurableSet (poleCell n q a) :=
  (shortArcCell_measurable ..).diff (ordinaryArcs_measurable ..)

set_option maxHeartbeats 2500000 in
def numerators (q : ℕ) : Finset ℕ :=
  (Finset.range (q + 1)).filter (fun a => a.Coprime q)

set_option maxHeartbeats 2500000 in
theorem mem_numerators {q a : ℕ} : a ∈ numerators q ↔ a ≤ q ∧ a.Coprime q := by
  simp only [numerators, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

set_option maxHeartbeats 2500000 in
private theorem numerators_card_le (q : ℕ) (hq : 0 < q) :
    (numerators q).card ≤ 2 * q.totient := by
  let s := (Finset.range q).filter (fun a => a.Coprime q)
  have hs : s.card = q.totient := by
    rw [Nat.totient_eq_card_coprime]
    apply congrArg Finset.card
    ext a
    simp only [s, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩
  have hCard : (numerators q).card ≤ s.card + 1 := by
    unfold numerators
    rw [Finset.range_add_one, Finset.filter_insert]
    change (if q.Coprime q then insert q s else s).card ≤ s.card + 1
    split
    · exact Finset.card_insert_le _ _
    · omega
  have hPos := Nat.totient_pos.mpr hq
  omega

set_option maxHeartbeats 2500000 in
theorem shortRadius_le_half {n q : ℕ} (hn : 1 ≤ n) : shortRadius n q ≤ 1 / 2 := by
  have hnx : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : (1 : ℝ) ≤ max ((n : ℝ) ^ (7 / 20 : ℝ)) ((n : ℝ) ^ (1 / 5 : ℝ) * (q : ℝ)^2) :=
    (Real.one_le_rpow hnx (by norm_num)).trans (le_max_left _ _)
  unfold shortRadius
  apply div_le_div_of_nonneg_left zero_le_one (by norm_num)
  linarith only [hr]


set_option maxHeartbeats 2500000 in
theorem shortRadius_le_uniform {n : ℕ} (hn : 1 ≤ n) (q : ℕ) :
    shortRadius n q ≤ 1 / (30 * (n : ℝ)^(7 / 20 : ℝ)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  unfold shortRadius
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))

set_option maxHeartbeats 2500000 in
theorem shortRadius_le_quadratic {n q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q) :
    shortRadius n q ≤ 1 / (30 * ((n : ℝ)^(1 / 5 : ℝ) * (q : ℝ)^2)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q from hq)
  unfold shortRadius
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))

set_option maxHeartbeats 2500000 in
private theorem shortCap_le_previous {n : ℕ} (hn : 1 ≤ n) :
    shortCap n ≤ previousWideCap n := by
  have hnx : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold shortCap previousWideCap
  exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hnx (by norm_num))

set_option maxHeartbeats 2500000 in
private theorem previousWideCap_pos {n : ℕ} (hn : 1 ≤ n) : 0 < previousWideCap n := by
  have hnx : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h : 1 ≤ previousWideCap n := by
    unfold previousWideCap
    exact Nat.le_floor (by simpa using Real.one_le_rpow hnx (by norm_num : (0 : ℝ) ≤ 2 / 5))
  omega

/- The first excluded cap supplies the lower endpoint of the offset interval. -/
set_option maxHeartbeats 2500000 in
theorem lower_offset_of_mem_poleCell {n q a : ℕ} (hq : 1 ≤ q) (hQ : q ≤ previousWideCap n)
    (ha : a ∈ numerators q) {t : ℝ} (ht : t ∈ poleCell n q a) :
    (previousWideCap n : ℝ) / ((q : ℝ) * (n : ℝ)) < |t - (a : ℝ) / q| := by
  apply lt_of_not_ge
  intro h
  obtain ⟨ha', hcop⟩ := mem_numerators.mp ha
  exact ht.2 ⟨q, a, hq, hQ, ha', hcop, h⟩

set_option maxHeartbeats 2500000 in
noncomputable def polePhase (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

set_option maxHeartbeats 2500000 in
noncomputable def poleGeomSum (n : ℕ) (β : ℝ) : ℂ :=
  ∑ k ∈ Finset.range n, polePhase ((k : ℝ)*β)

set_option maxHeartbeats 2500000 in
private theorem norm_polePhase (x : ℝ) : ‖polePhase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

set_option maxHeartbeats 2500000 in
private theorem polePhase_pow (j : ℕ) (β : ℝ) :
    polePhase ((j : ℝ) * β) = polePhase β ^ j := by
  unfold polePhase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 2500000 in
theorem norm_poleGeomSum_le (n : ℕ) (β : ℝ) : ‖poleGeomSum n β‖ ≤ n := by
  calc
    _ ≤ ∑ k ∈ Finset.range n, ‖polePhase ((k : ℝ)*β)‖ := norm_sum_le _ _
    _ = n := by simp [norm_polePhase]

/- The chord bound and geometric-series argument specialize the proof of
`goldbach_geometric_sum_le_inv_twice_round_distance` in goldbach-proofs PR
2486 (revision f3613cf846dfb3e7fe7d04fe6ce51c6ee25e7d4f) to the central period.
The multiplicative estimate includes the offset zero. -/
set_option maxHeartbeats 2500000 in
theorem abs_mul_norm_poleGeomSum_le_half (n : ℕ) {β : ℝ} (hβ : |β| ≤ 1/2) :
    |β| * ‖poleGeomSum n β‖ ≤ 1/2 := by
  have harg : |Real.pi * β| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos, show Real.pi / 2 = Real.pi * (1 / 2) by ring]
    exact mul_le_mul_of_nonneg_left hβ Real.pi_pos.le
  have hsin : 2 * |β| ≤ |Real.sin (Real.pi * β)| := calc
    _ = 2 / Real.pi * |Real.pi * β| := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      field_simp [Real.pi_pos.ne']
    _ ≤ _ := Real.mul_abs_le_abs_sin harg
  have hchord : 4 * |β| ≤ ‖polePhase β - 1‖ := by
    unfold polePhase
    rw [mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
      show (2 * Real.pi * β) / 2 = Real.pi * β by ring, Real.norm_eq_abs, abs_mul]
    norm_num
    linarith
  have hprod : ‖poleGeomSum n β‖ * ‖polePhase β - 1‖ ≤ 2 := by
    unfold poleGeomSum
    simp_rw [polePhase_pow]
    rw [← norm_mul, geom_sum_mul]
    calc
      _ ≤ ‖polePhase β ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by norm_num [norm_pow, norm_polePhase]
  linarith only [(mul_le_mul_of_nonneg_left hchord (norm_nonneg (poleGeomSum n β))).trans hprod]

set_option maxHeartbeats 2500000 in
private noncomputable def lorentz (r c t : ℝ) := 1 / (r^2 + (t - c)^2)

set_option maxHeartbeats 2500000 in
private theorem lorentzContinuous {r : ℝ} (hr : 0 < r) (c : ℝ) :
    Continuous (lorentz r c) := by
  unfold lorentz
  fun_prop (disch := intro t; positivity)

set_option maxHeartbeats 2500000 in
private theorem lorentzIntegral {r : ℝ} (hr : 0 < r) (c : ℝ) :
    (∫ t in (0 : ℝ)..1, lorentz r c t) ≤ Real.pi / r := by
  let F := fun t : ℝ => Real.arctan ((t - c) / r) / r
  have deriv (t : ℝ) : HasDerivAt F (lorentz r c t) t := by
    have h := (((Real.hasDerivAt_arctan ((t - c) / r)).comp t
      (((hasDerivAt_id t).sub_const c).div_const r)).div_const r)
    have eq : lorentz r c t = 1 / (1 + ((t - c) / r)^2) * (1 / r) / r := by
      unfold lorentz
      field_simp
    rw [eq]
    exact h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => deriv t)
    ((lorentzContinuous hr c).intervalIntegrable ..)]
  dsimp [F]
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ hr.le
  have ha := Real.arctan_lt_pi_div_two ((1 - c) / r)
  have hb := Real.neg_pi_div_two_lt_arctan ((0 - c) / r)
  linarith

/- The geometric tail on the integer interval (M,n]. -/
set_option maxHeartbeats 2500000 in
def geometricTail (M n : ℕ) (β : ℝ) : ℂ :=
  ∑ k ∈ Finset.Ioc M n, polePhase ((k : ℝ) * β)

set_option maxHeartbeats 2500000 in
private theorem geometricTail_eq (M n : ℕ) (β : ℝ) :
    geometricTail M n β = polePhase (((M + 1 : ℕ) : ℝ) * β) * poleGeomSum (n - M) β := by
  have hInterval : Finset.Ioc M n = Finset.Ico (M + 1) (n + 1) := by
    ext k
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  unfold geometricTail poleGeomSum
  rw [hInterval, Finset.sum_Ico_eq_sum_range, show n + 1 - (M + 1) = n - M by omega,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [polePhase_pow, pow_add]

set_option maxHeartbeats 2500000 in
theorem abs_mul_norm_geometricTail_le_half (M n : ℕ) {β : ℝ} (hβ : |β| ≤ 1 / 2) :
    |β| * ‖geometricTail M n β‖ ≤ 1 / 2 := by
  rw [geometricTail_eq, norm_mul, norm_polePhase, one_mul]
  exact abs_mul_norm_poleGeomSum_le_half _ hβ

set_option maxHeartbeats 2500000 in
def pole (M n q a : ℕ) (t : ℝ) : ℂ :=
  (ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ) * geometricTail M n (t - (a : ℝ) / q)

set_option maxHeartbeats 2500000 in
theorem pole_continuous (M n q a : ℕ) : Continuous (pole M n q a) := by
  unfold pole geometricTail polePhase
  fun_prop

set_option maxHeartbeats 2500000 in
theorem indicator_integrable {s : Set ℝ} (hs : MeasurableSet s)
    {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable (s.indicator f) volume (0 : ℝ) 1 :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    ((hf.intervalIntegrable (0 : ℝ) 1).1.indicator hs)

set_option maxHeartbeats 2500000 in
theorem pole_integrable (M n q a : ℕ) :
    IntervalIntegrable ((poleCell n q a).indicator (fun t => ‖pole M n q a t‖^2)) volume
      (0 : ℝ) 1 :=
  indicator_integrable (poleCell_measurable ..) ((pole_continuous ..).norm.pow 2)

set_option maxHeartbeats 2500000 in
private theorem pole_sq_le_lorentz (M n q a : ℕ) {r : ℝ} (hr : 0 < r) (hq : 0 < q)
    {t : ℝ} (hlo : r ≤ |t - (a : ℝ) / q|) (hhi : |t - (a : ℝ) / q| ≤ 1 / 2) :
    ‖pole M n q a t‖^2 ≤ (1 / (2 * (q.totient : ℝ)^2)) * lorentz r ((a : ℝ) / q) t := by
  let β := t - (a : ℝ) / q
  let G := ‖geometricTail M n β‖
  have hG : 0 ≤ G := norm_nonneg _
  have hμ : ‖(ArithmeticFunction.moebius q : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast, ← Int.cast_abs]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have h0 : |β| * G ≤ 1 / 2 := abs_mul_norm_geometricTail_le_half M n hhi
  have hSq := pow_le_pow_left₀ (mul_nonneg (abs_nonneg β) hG) h0 2
  rw [mul_pow, sq_abs] at hSq
  have hrSq := pow_le_pow_left₀ hr.le (show r ≤ |β| from hlo) 2
  rw [sq_abs] at hrSq
  have hCross := mul_le_mul_of_nonneg_right hrSq (sq_nonneg G)
  have hdecay : G^2 ≤ (1 / 2) * lorentz r ((a : ℝ) / q) t := by
    unfold lorentz
    rw [mul_one_div]
    change G^2 ≤ (1 / 2) / (r^2 + β^2)
    apply (le_div_iff₀ (by positivity)).2
    nlinarith only [hCross, hSq]
  unfold pole
  rw [norm_mul, norm_div, Complex.norm_natCast, mul_pow, div_pow]
  change ‖(ArithmeticFunction.moebius q : ℂ)‖^2 / (q.totient : ℝ)^2 * G^2 ≤ _
  calc
    _ ≤ (1 / (q.totient : ℝ)^2) * G^2 :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right
          (by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hμ 2)
          (sq_nonneg _)) (sq_nonneg _)
    _ ≤ (1 / (q.totient : ℝ)^2) * ((1 / 2) * lorentz r ((a : ℝ) / q) t) :=
      mul_le_mul_of_nonneg_left hdecay (by positivity)
    _ = _ := by ring

/- Bound a geometrically truncated pole after excluding the old major arc. -/
set_option maxHeartbeats 2500000 in
theorem pole_cell_integral_le (M n q a : ℕ) (hn : 1 ≤ n) (hq : 1 ≤ q)
    (hQ : q ≤ previousWideCap n) (ha : a ∈ numerators q) :
    (∫ t in (0 : ℝ)..1, (poleCell n q a).indicator (fun t => ‖pole M n q a t‖^2) t) ≤
      2 * (n : ℝ) * (q : ℝ) / ((previousWideCap n : ℝ) * (q.totient : ℝ)^2) := by
  let r := (previousWideCap n : ℝ) / ((q : ℝ) * (n : ℝ))
  let c := (a : ℝ) / q
  let k := 1 / (2 * (q.totient : ℝ)^2)
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hPR : (0 : ℝ) < previousWideCap n := by exact_mod_cast previousWideCap_pos hn
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hr : 0 < r := by dsimp only [r]; positivity
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, k * lorentz r c t := by
      apply intervalIntegral.integral_mono_on zero_le_one (pole_integrable ..)
        (((lorentzContinuous hr c).intervalIntegrable ..).const_mul k)
      intro t _
      by_cases ht : t ∈ poleCell n q a
      · rw [Set.indicator_of_mem ht]
        exact pole_sq_le_lorentz M n q a hr hq
          (lower_offset_of_mem_poleCell hq hQ ha ht).le (ht.1.trans (shortRadius_le_half hn))
      · rw [Set.indicator_of_notMem ht]
        exact mul_nonneg hk (by unfold lorentz; positivity)
    _ = k * (∫ t in (0 : ℝ)..1, lorentz r c t) := intervalIntegral.integral_const_mul ..
    _ ≤ k * (Real.pi / r) := mul_le_mul_of_nonneg_left (lorentzIntegral hr c) hk
    _ ≤ k * (4 / r) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right Real.pi_lt_four.le hr.le) hk
    _ = _ := by dsimp only [r, k]; field_simp [hPR.ne', hφ.ne', hqR.ne', hnR.ne']; ring

set_option maxHeartbeats 2500000 in
def poleEnergy (M n : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∑ q ∈ Finset.Icc 1 (shortCap n), ∑ a ∈ numerators q,
    (poleCell n q a).indicator (fun t => ‖pole M n q a t‖^2) t

set_option maxHeartbeats 2500000 in
theorem poleEnergy_eq_sum (M n : ℕ) :
    poleEnergy M n =
      ∑ q ∈ Finset.Icc 1 (shortCap n), ∑ a ∈ numerators q,
        ∫ t in (0 : ℝ)..1, (poleCell n q a).indicator (fun t => ‖pole M n q a t‖^2) t := by
  have hInt (q : ℕ) : IntervalIntegrable
      (fun t => ∑ a ∈ numerators q, (poleCell n q a).indicator (fun t => ‖pole M n q a t‖^2) t)
        volume (0 : ℝ) 1 := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum (numerators q)
      (fun a _ => pole_integrable M n q a)
  unfold poleEnergy
  rw [intervalIntegral.integral_finsetSum (fun q _ => hInt q)]
  simp_rw [intervalIntegral.integral_finsetSum (fun a _ => pole_integrable M n _ a)]

set_option maxHeartbeats 2500000 in
private theorem pole_modulus_le (M n q : ℕ) (hn : 1 ≤ n) (hq : 1 ≤ q) (hQ : q ≤ shortCap n) :
    (∑ a ∈ numerators q,
      ∫ t in (0 : ℝ)..1, (poleCell n q a).indicator (fun t => ‖pole M n q a t‖^2) t) ≤
        32 * (n : ℝ) * (1 + Real.log (n : ℝ)) / (previousWideCap n : ℝ) := by
  let x : ℝ := n
  let L := 1 + Real.log x
  have hx : 1 ≤ x := by dsimp only [x]; exact_mod_cast hn
  have hx₀ := zero_lt_one.trans_le hx
  have hL : 0 ≤ L := by dsimp only [L]; linarith [Real.log_nonneg hx]
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hP : (0 : ℝ) < previousWideCap n := by exact_mod_cast previousWideCap_pos hn
  have hQx : (shortCap n : ℝ) ≤ x^(3/10 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hx₀.le _)
  have hqQ : (q : ℝ) ≤ (shortCap n : ℝ) := by exact_mod_cast hQ
  have hqx : (q : ℝ) ≤ x :=
    (hqQ.trans hQx).trans ((Real.rpow_le_rpow_of_exponent_le hx
      (show (3/10 : ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one x))
  have hq₂ : ((q + 2 : ℕ) : ℝ) ≤ 3*x := by push_cast; linarith only [hqx, hx]
  have hlog := Real.log_le_log (show (0 : ℝ) < ((q + 2 : ℕ) : ℝ) by positivity) hq₂
  rw [Real.log_mul (by norm_num) hx₀.ne'] at hlog
  have hlog₃ : Real.log 3 ≤ 2 := by
    linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
  have hRatio : (q : ℝ) / (q.totient : ℝ) ≤ 8*L := by
    have hr := DeepThreeQuarters.totient_ratio_le_four_log q hq
    dsimp only [L]
    linarith only [hr, hlog, hlog₃, Real.log_nonneg hx]
  let K := 2 * x * (q : ℝ) / ((previousWideCap n : ℝ) * (q.totient : ℝ)^2)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hCard : ((numerators q).card : ℝ) ≤ 2 * (q.totient : ℝ) := by
    exact_mod_cast numerators_card_le q hq
  calc
    _ ≤ ∑ _a ∈ numerators q, K :=
      Finset.sum_le_sum fun a ha => pole_cell_integral_le M n q a hn hq
        (hQ.trans (shortCap_le_previous hn)) ha
    _ = ((numerators q).card : ℝ) * K := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (q.totient : ℝ)) * K := mul_le_mul_of_nonneg_right hCard hK
    _ = (4 * x / (previousWideCap n : ℝ)) * ((q : ℝ) / (q.totient : ℝ)) := by
      dsimp only [K]
      field_simp [hφ.ne', hP.ne'] <;> ring
    _ ≤ (4 * x / (previousWideCap n : ℝ)) * (8*L) :=
      mul_le_mul_of_nonneg_left hRatio (by positivity)
    _ = _ := by dsimp only [x, L]; ring

/- The integrals of the truncated poles are uniformly small over the widened cap. -/
set_option maxHeartbeats 2500000 in
theorem poleEnergy_le (M n : ℕ) (hn : 1 ≤ n) :
    poleEnergy M n ≤ 64 * (n : ℝ)^(9/10 : ℝ) * (1 + Real.log (n : ℝ)) := by
  let x : ℝ := n
  let L := 1 + Real.log x
  have hx : 1 ≤ x := by dsimp only [x]; exact_mod_cast hn
  have hx₀ := zero_lt_one.trans_le hx
  have hL : 0 ≤ L := by dsimp only [L]; linarith [Real.log_nonneg hx]
  have hPpos : (0 : ℝ) < previousWideCap n := by exact_mod_cast previousWideCap_pos hn
  have hP₁ : (1 : ℝ) ≤ previousWideCap n := by
    exact_mod_cast (previousWideCap_pos hn : 1 ≤ previousWideCap n)
  have hPs : x^(2/5 : ℝ) / 2 ≤ (previousWideCap n : ℝ) := by
    have h := Nat.lt_floor_add_one (x^(2/5 : ℝ))
    change x^(2/5 : ℝ) < (previousWideCap n : ℝ) + 1 at h
    linarith only [h, hP₁]
  have hQ : (shortCap n : ℝ) ≤ x^(3/10 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hx₀.le _)
  have hDen : (Finset.Icc 1 (shortCap n)).card = shortCap n := by simp [Nat.card_Icc]
  rw [poleEnergy_eq_sum]
  calc
    _ ≤ ∑ _q ∈ Finset.Icc 1 (shortCap n), 32*x*L / (previousWideCap n : ℝ) :=
      Finset.sum_le_sum fun q hq =>
        pole_modulus_le M n q hn (Finset.mem_Icc.mp hq).1 (Finset.mem_Icc.mp hq).2
    _ = 32*x*L*(shortCap n : ℝ) / (previousWideCap n : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, hDen]
      ring
    _ ≤ 32*x*L*x^(3/10 : ℝ) / (previousWideCap n : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hQ (by positivity)) hPpos.le
    _ ≤ 32*x*L*x^(3/10 : ℝ) / (x^(2/5 : ℝ)/2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hPs
    _ = 64 * ((x^(1 : ℝ)*x^(3/10 : ℝ))/x^(2/5 : ℝ)) * L := by
      rw [Real.rpow_one]
      ring
    _ = _ := by
      rw [← Real.rpow_add hx₀, ← Real.rpow_sub hx₀]
      norm_num [x, L]

set_option maxHeartbeats 2500000 in
theorem eventually_poleEnergy_le (M : ℕ → ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, poleEnergy (M n) n ≤ ε * (n : ℝ) / (1 + Real.log (n : ℝ))^2 := by
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hSmall := ((isLittleO_log_rpow_rpow_atTop (3 : ℝ)
    (by norm_num : (0 : ℝ) < 1/10)).comp_tendsto hNat).bound
      (by positivity : 0 < ε/512)
  have hLog := (Real.tendsto_log_atTop.comp hNat).eventually_ge_atTop (1 : ℝ)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hLog, hSmall] with n hn hlog hs
  let x : ℝ := n
  have hx₀ : 0 < x := by dsimp only [x]; exact_mod_cast (show 0 < n by omega)
  have hlog' : 1 ≤ Real.log x := hlog
  have hsmall : (Real.log x)^3 ≤ (ε/512)*x^(1/10 : ℝ) := by
    have h : |(Real.log x)^(3 : ℝ)| ≤ (ε/512)*x^(1/10 : ℝ) := by
      simpa only [Function.comp_apply, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg hx₀.le (1/10 : ℝ)), x] using hs
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    exact (le_abs_self _).trans h
  have hLogCube : (1 + Real.log x)^3 ≤ (2 * Real.log x)^3 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hlog']) 3
  apply (le_div_iff₀ (by positivity : 0 < (1 + Real.log x)^2)).mpr
  calc
    _ ≤ (64*x^(9/10 : ℝ)*(1 + Real.log x)) * (1 + Real.log x)^2 :=
      mul_le_mul_of_nonneg_right (poleEnergy_le (M n) n hn) (sq_nonneg _)
    _ = (64*x^(9/10 : ℝ)) * (1 + Real.log x)^3 := by ring
    _ ≤ (64*x^(9/10 : ℝ)) * (2 * Real.log x)^3 :=
      mul_le_mul_of_nonneg_left hLogCube (by positivity)
    _ = 512 * (Real.log x)^3 * x^(9/10 : ℝ) := by ring
    _ ≤ (512 * ((ε/512) * x^(1/10 : ℝ))) * x^(9/10 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall (by norm_num)) (by positivity)
    _ = ε * x := by
      rw [show (512 : ℝ)*(ε/512*x^(1/10 : ℝ))*x^(9/10 : ℝ) =
          ε*(x^(1/10 : ℝ)*x^(9/10 : ℝ)) by ring, ← Real.rpow_add hx₀,
          show (1/10 : ℝ) + 9/10 = 1 by norm_num, Real.rpow_one]

end

end PacketFixedWindowPole
end

section
open Filter Finset MeasureTheory
open scoped BigOperators Interval Topology

namespace PacketFixedWindowPole

noncomputable section

set_option maxHeartbeats 2500000 in
def packetLength (n : ℕ) : ℕ := max 1 (Nat.log 2 n / 2)

set_option maxHeartbeats 2500000 in
def gridCutoff (n : ℕ) : ℕ := Nat.log 2 (n + 2)^2

set_option maxHeartbeats 2500000 in
def resonanceValue (n : ℕ) (t : ℝ) : ℝ :=
  (∑ j ∈ Finset.range (packetLength n), Real.cos (2 * Real.pi * (2 : ℝ)^(j + 1) * t)) /
    (packetLength n : ℝ)

set_option maxHeartbeats 2500000 in
def narrowExterior (n : ℕ) : Set ℝ :=
  {t | t ∉ ordinaryArcs n (gridCutoff n) ∧ 1 / 2 < resonanceValue n t ∧
    t ∉ ordinaryArcs n ((gridCutoff n)^2)} \
    ordinaryArcs n ⌊(n : ℝ) ^ (2 / 7 : ℝ)⌋₊

set_option maxHeartbeats 2500000 in
def excludedMixedCap (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (829 / 2000 : ℝ)⌋₊

set_option maxHeartbeats 2500000 in
def excludedMixedRadius (n q : ℕ) : ℝ :=
  (⌊min ((n : ℝ) ^ (499 / 1000 : ℝ)) ((n : ℝ) ^ (829 / 1000 : ℝ) / (q : ℝ))⌋₊ : ℝ) /
    ((q : ℝ) * (n : ℝ))

set_option maxHeartbeats 2500000 in
def excludedMixedArcs (n : ℕ) : Set ℝ :=
  rationalArcs (excludedMixedCap n) (excludedMixedRadius n)

set_option maxHeartbeats 2500000 in
def exactExterior (n : ℕ) : Set ℝ :=
  (narrowExterior n \ ordinaryArcs n (previousWideCap n)) \ excludedMixedArcs n

set_option maxHeartbeats 2500000 in
def shortExterior (n : ℕ) : Set ℝ := exactExterior n ∩ shortArcs n

set_option maxHeartbeats 2500000 in
def shortCell (n q a : ℕ) : Set ℝ := shortArcCell n q a ∩ exactExterior n

/- The level band with the two exact exterior exclusions of the frozen task. -/
set_option maxHeartbeats 2500000 in
def frozenBand (n : ℕ) (y : ℝ) (T : ℝ → ℂ) : Set ℝ :=
  ((narrowExterior n ∩ {t | y / 2 < ‖T t‖^2 ∧ ‖T t‖^2 ≤ 4 * y}) \
    ordinaryArcs n (previousWideCap n)) \ excludedMixedArcs n

set_option maxHeartbeats 2500000 in
def shortBand (n : ℕ) (y : ℝ) (T : ℝ → ℂ) : Set ℝ := frozenBand n y T ∩ shortArcs n

set_option maxHeartbeats 2500000 in
theorem narrowExterior_measurable (n : ℕ) : MeasurableSet (narrowExterior n) := by
  have hv : Continuous (resonanceValue n) := by unfold resonanceValue; fun_prop
  exact (((ordinaryArcs_measurable n (gridCutoff n)).compl.inter
    ((isOpen_lt (continuous_const : Continuous (fun _ : ℝ => (1 / 2 : ℝ))) hv).measurableSet.inter
      (ordinaryArcs_measurable n ((gridCutoff n)^2)).compl)).diff (ordinaryArcs_measurable ..))

set_option maxHeartbeats 2500000 in
theorem excludedMixedArcs_measurable (n : ℕ) : MeasurableSet (excludedMixedArcs n) :=
  rationalArcs_measurable _ _

set_option maxHeartbeats 2500000 in
theorem exactExterior_measurable (n : ℕ) : MeasurableSet (exactExterior n) :=
  ((narrowExterior_measurable n).diff (ordinaryArcs_measurable ..)).diff
    (excludedMixedArcs_measurable n)

set_option maxHeartbeats 2500000 in
theorem shortExterior_measurable (n : ℕ) : MeasurableSet (shortExterior n) :=
  (exactExterior_measurable n).inter (shortArcs_measurable n)

set_option maxHeartbeats 2500000 in
theorem shortCell_measurable (n q a : ℕ) : MeasurableSet (shortCell n q a) :=
  (shortArcCell_measurable n q a).inter (exactExterior_measurable n)

set_option maxHeartbeats 2500000 in
theorem frozenBand_measurable (n : ℕ) (y : ℝ) {T : ℝ → ℂ} (hT : Continuous T) :
    MeasurableSet (frozenBand n y T) := by
  have hsq : Continuous (fun t => ‖T t‖^2) := hT.norm.pow 2
  exact (((narrowExterior_measurable n).inter
    ((isOpen_lt (continuous_const : Continuous (fun _ : ℝ => y/2)) hsq).measurableSet.inter
      (isClosed_le hsq continuous_const).measurableSet)).diff
        (ordinaryArcs_measurable ..)).diff (excludedMixedArcs_measurable n)

set_option maxHeartbeats 2500000 in
theorem shortBand_measurable (n : ℕ) (y : ℝ) {T : ℝ → ℂ} (hT : Continuous T) :
    MeasurableSet (shortBand n y T) :=
  (frozenBand_measurable n y hT).inter (shortArcs_measurable n)


set_option maxHeartbeats 2500000 in
theorem shortCell_support {n q a : ℕ} {W : ℝ} (hW : shortRadius n q ≤ W)
    {t : ℝ} (ht : t ∈ shortCell n q a) : |t - (a : ℝ) / q| ≤ W :=
  (show |t - (a : ℝ) / q| ≤ shortRadius n q from ht.1).trans hW

set_option maxHeartbeats 2500000 in
theorem shortCell_strict {n q a : ℕ} {t : ℝ} (ht : t ∈ shortCell n q a) :
    (1 / 2 : ℝ) < resonanceValue n t :=
  ht.2.1.1.1.2.1

set_option maxHeartbeats 2500000 in
def offsetResidual (M n q a : ℕ) (W : ℝ → ℂ) (β : ℝ) : ℂ :=
  W (β + (a : ℝ) / q) -
    (ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ) * geometricTail M n β

set_option maxHeartbeats 2500000 in
theorem offsetResidual_continuous (M n q a : ℕ) {W : ℝ → ℂ} (hW : Continuous W) :
    Continuous (offsetResidual M n q a W) := by
  unfold offsetResidual geometricTail polePhase
  fun_prop

set_option maxHeartbeats 2500000 in
theorem offsetResidual_translate (M n q a : ℕ) (W : ℝ → ℂ) (t : ℝ) :
    offsetResidual M n q a W (t - (a : ℝ) / q) = W t - pole M n q a t := by
  simp only [offsetResidual, sub_add_cancel, pole]

set_option maxHeartbeats 2500000 in
def residualEnergy (M n : ℕ) (W : ℝ → ℂ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∑ q ∈ Finset.Icc 1 (shortCap n), ∑ a ∈ numerators q,
    (shortCell n q a).indicator (fun t => ‖W t - pole M n q a t‖^2) t

set_option maxHeartbeats 2500000 in
def shortEnergy (n : ℕ) (W : ℝ → ℂ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (shortExterior n).indicator (fun t => ‖W t‖^2) t

set_option maxHeartbeats 2500000 in
def prefixEnergy (V W : ℝ → ℂ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ‖V t - W t‖^2

set_option maxHeartbeats 2500000 in
def approximationEnergy (n : ℕ) (V T : ℝ → ℂ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (narrowExterior n).indicator (fun t => ‖V t - T t‖^2) t

set_option maxHeartbeats 2500000 in
private theorem band_finite_integrable {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ)
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume (0 : ℝ) 1) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume (0 : ℝ) 1 := by
  simpa only [Finset.sum_fn] using IntervalIntegrable.sum s h

set_option maxHeartbeats 2500000 in
theorem shortEnergy_le_from_arcs (M n : ℕ) {W : ℝ → ℂ} (hW : Continuous W) :
    shortEnergy n W ≤ 2 * (poleEnergy M n + residualEnergy M n W) := by
  let p (q a : ℕ) := (poleCell n q a).indicator (fun t => ‖pole M n q a t‖^2)
  let r (q a : ℕ) := (shortCell n q a).indicator (fun t => ‖W t - pole M n q a t‖^2)
  let P (t : ℝ) := ∑ q ∈ Finset.Icc 1 (shortCap n), ∑ a ∈ numerators q, p q a t
  let R (t : ℝ) := ∑ q ∈ Finset.Icc 1 (shortCap n), ∑ a ∈ numerators q, r q a t
  have hPi : IntervalIntegrable P volume (0 : ℝ) 1 := by
    apply band_finite_integrable
    intro q _
    apply band_finite_integrable
    intro a _
    exact pole_integrable M n q a
  have hRi : IntervalIntegrable R volume (0 : ℝ) 1 := by
    apply band_finite_integrable
    intro q _
    apply band_finite_integrable
    intro a _
    exact indicator_integrable (shortCell_measurable ..) ((hW.sub (pole_continuous ..)).norm.pow 2)
  have hWi := indicator_integrable (shortExterior_measurable n) (hW.norm.pow 2)
  have hp0 (q a : ℕ) (t : ℝ) : 0 ≤ p q a t :=
    Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
  have hr0 (q a : ℕ) (t : ℝ) : 0 ≤ r q a t :=
    Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
  have hpoint (t : ℝ) : (shortExterior n).indicator (fun t => ‖W t‖^2) t ≤
      2 * (P t + R t) := by
    by_cases ht : t ∈ shortExterior n
    · obtain ⟨q, a, hq, hb, ha, hcop, hArc⟩ := ht.2
      have hNum : a ∈ numerators q := mem_numerators.mpr ⟨ha, hcop⟩
      have hDen : q ∈ Finset.Icc 1 (shortCap n) := Finset.mem_Icc.mpr ⟨hq, hb⟩
      have hp : t ∈ poleCell n q a := ⟨hArc, ht.1.1.2⟩
      have hr : t ∈ shortCell n q a := ⟨hArc, ht.1⟩
      have hP : ‖pole M n q a t‖^2 ≤ P t := by
        calc
          _ = p q a t := (Set.indicator_of_mem hp _).symm
          _ ≤ ∑ u ∈ numerators q, p q u t := Finset.single_le_sum (fun u _ => hp0 q u t) hNum
          _ ≤ _ := Finset.single_le_sum
            (fun s _ => Finset.sum_nonneg (fun u _ => hp0 s u t)) hDen
      have hR : ‖W t - pole M n q a t‖^2 ≤ R t := by
        calc
          _ = r q a t := (Set.indicator_of_mem hr _).symm
          _ ≤ ∑ u ∈ numerators q, r q u t := Finset.single_le_sum (fun u _ => hr0 q u t) hNum
          _ ≤ _ := Finset.single_le_sum
            (fun s _ => Finset.sum_nonneg (fun u _ => hr0 s u t)) hDen
      have hTri := norm_add_le (W t - pole M n q a t) (pole M n q a t)
      rw [sub_add_cancel] at hTri
      have hSq := pow_le_pow_left₀ (norm_nonneg _) hTri 2
      rw [Set.indicator_of_mem ht]
      nlinarith only [hSq, hP, hR, sq_nonneg (‖W t - pole M n q a t‖ - ‖pole M n q a t‖)]
    · rw [Set.indicator_of_notMem ht]
      exact mul_nonneg (by norm_num) (add_nonneg
        (Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun a _ => hp0 q a t)
        (Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun a _ => hr0 q a t))
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, 2 * (P t + R t) :=
      intervalIntegral.integral_mono_on zero_le_one hWi ((hPi.add hRi).const_mul 2)
        (fun t _ => hpoint t)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hPi hRi]
      rfl

set_option maxHeartbeats 2500000 in
theorem shortEnergy_le_from_prefix (n : ℕ) {V W : ℝ → ℂ}
    (hV : Continuous V) (hW : Continuous W) :
    shortEnergy n V ≤ 2 * (prefixEnergy V W + shortEnergy n W) := by
  let u (t : ℝ) := ‖V t - W t‖^2
  let w (t : ℝ) := (shortExterior n).indicator (fun s => ‖W s‖^2) t
  have hui : IntervalIntegrable u volume (0 : ℝ) 1 :=
    ((hV.sub hW).norm.pow 2).intervalIntegrable ..
  have hwi : IntervalIntegrable w volume (0 : ℝ) 1 :=
    indicator_integrable (shortExterior_measurable n) (hW.norm.pow 2)
  have hvi := indicator_integrable (shortExterior_measurable n) (hV.norm.pow 2)
  have hpoint (t : ℝ) : (shortExterior n).indicator (fun t => ‖V t‖^2) t ≤
      2 * (u t + w t) := by
    by_cases ht : t ∈ shortExterior n
    · have hTri := norm_add_le (V t - W t) (W t)
      rw [sub_add_cancel] at hTri
      have hSq := pow_le_pow_left₀ (norm_nonneg _) hTri 2
      rw [Set.indicator_of_mem ht]
      dsimp only [u, w]
      rw [Set.indicator_of_mem ht]
      nlinarith only [hSq, sq_nonneg (‖V t - W t‖ - ‖W t‖)]
    · rw [Set.indicator_of_notMem ht]
      exact mul_nonneg (by norm_num)
        (add_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _))
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, 2 * (u t + w t) :=
      intervalIntegral.integral_mono_on zero_le_one hvi ((hui.add hwi).const_mul 2)
        (fun t _ => hpoint t)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hui hwi]
      rfl

set_option maxHeartbeats 2500000 in
theorem short_band_le_from_energies (n : ℕ) (y : ℝ) {T V : ℝ → ℂ} (hT : Continuous T)
    (hV : Continuous V) :
    y * (∫ t in (0 : ℝ)..1, (shortBand n y T).indicator (fun _ => (1 : ℝ)) t) ≤
      4 * (approximationEnergy n V T + shortEnergy n V) := by
  let Y := shortBand n y T
  let e (t : ℝ) := (narrowExterior n).indicator (fun s => ‖V s - T s‖^2) t
  let w (t : ℝ) := (shortExterior n).indicator (fun s => ‖V s‖^2) t
  have hYi := indicator_integrable (shortBand_measurable n y hT)
    (continuous_const : Continuous (fun _ : ℝ => (1 : ℝ)))
  have hEi : IntervalIntegrable e volume (0 : ℝ) 1 :=
    indicator_integrable (narrowExterior_measurable n) ((hV.sub hT).norm.pow 2)
  have hWi : IntervalIntegrable w volume (0 : ℝ) 1 :=
    indicator_integrable (shortExterior_measurable n) (hV.norm.pow 2)
  have hpoint (t : ℝ) : y * Y.indicator (fun _ => (1 : ℝ)) t ≤ 4 * (e t + w t) := by
    by_cases ht : t ∈ Y
    · have hNarrow : t ∈ narrowExterior n := ht.1.1.1.1
      have hExact : t ∈ exactExterior n := ⟨⟨hNarrow, ht.1.1.2⟩, ht.1.2⟩
      have hShort : t ∈ shortExterior n := ⟨hExact, ht.2⟩
      have hLower : y / 2 < ‖T t‖^2 := ht.1.1.1.2.1
      have hTri := norm_sub_le (V t) (V t - T t)
      rw [sub_sub_cancel] at hTri
      have hSq := pow_le_pow_left₀ (norm_nonneg _) hTri 2
      rw [Set.indicator_of_mem ht, mul_one]
      dsimp only [e, w]
      rw [Set.indicator_of_mem hNarrow, Set.indicator_of_mem hShort]
      nlinarith only [hLower, hSq, sq_nonneg (‖V t‖ - ‖V t - T t‖)]
    · rw [Set.indicator_of_notMem ht, mul_zero]
      exact mul_nonneg (by norm_num)
        (add_nonneg (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)
          (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _))
  calc
    _ = ∫ t in (0 : ℝ)..1, y * Y.indicator (fun _ => (1 : ℝ)) t :=
      (intervalIntegral.integral_const_mul y _).symm
    _ ≤ ∫ t in (0 : ℝ)..1, 4 * (e t + w t) :=
      intervalIntegral.integral_mono_on zero_le_one (hYi.const_mul y) ((hEi.add hWi).const_mul 4)
        (fun t _ => hpoint t)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hEi hWi]
      rfl


set_option maxHeartbeats 2500000 in
theorem frozen_band_le_from_split (n : ℕ) (y : ℝ) {T : ℝ → ℂ} (hT : Continuous T)
    (hShort : y * (∫ t in (0 : ℝ)..1, (shortBand n y T).indicator (fun _ => (1 : ℝ)) t) ≤
      (n : ℝ) / (3200000 * (1 + Real.log (n : ℝ))^2))
    (hRemainder : y * (∫ t in (0 : ℝ)..1,
      (frozenBand n y T \ shortArcs n).indicator (fun _ => (1 : ℝ)) t) ≤
        (n : ℝ) / (3200000 * (1 + Real.log (n : ℝ))^2)) :
    y * (∫ t in (0 : ℝ)..1, (frozenBand n y T).indicator (fun _ => (1 : ℝ)) t) ≤
      (n : ℝ) / (1600000 * (1 + Real.log (n : ℝ))^2) := by
  let c : ℝ → ℝ := fun _ => 1
  let F := (frozenBand n y T).indicator c
  let A := (shortBand n y T).indicator c
  let B := (frozenBand n y T \ shortArcs n).indicator c
  have hA : IntervalIntegrable A volume (0 : ℝ) 1 :=
    indicator_integrable (shortBand_measurable n y hT) continuous_const
  have hB : IntervalIntegrable B volume (0 : ℝ) 1 :=
    indicator_integrable ((frozenBand_measurable n y hT).diff (shortArcs_measurable n)) continuous_const
  have hpoint (t : ℝ) : F t = A t + B t := by
    by_cases hF : t ∈ frozenBand n y T <;> by_cases hs : t ∈ shortArcs n <;>
      simp [F, A, B, shortBand, hF, hs]
  change y * (∫ t in (0 : ℝ)..1, F t) ≤ _
  change y * (∫ t in (0 : ℝ)..1, A t) ≤ _ at hShort
  change y * (∫ t in (0 : ℝ)..1, B t) ≤ _ at hRemainder
  calc
    _ = y * ((∫ t in (0 : ℝ)..1, A t) + ∫ t in (0 : ℝ)..1, B t) := by
      simp_rw [hpoint]
      rw [intervalIntegral.integral_add hA hB]
    _ ≤ 2 * ((n : ℝ) / (3200000 * (1 + Real.log (n : ℝ))^2)) := by
      rw [mul_add]
      linarith only [hShort, hRemainder]
    _ = _ := by simp only [div_mul_eq_div_div]; ring


set_option maxHeartbeats 2500000 in
def energyUnit (n : ℕ) : ℝ := (n : ℝ) / (256000000 * (1 + Real.log (n : ℝ))^2)

set_option maxHeartbeats 2500000 in
theorem eventually_short_band (M : ℕ → ℕ) (T V W : ℕ → ℝ → ℂ)
    (hT : ∀ n, Continuous (T n)) (hV : ∀ n, Continuous (V n)) (hW : ∀ n, Continuous (W n))
    (hApprox : ∀ᶠ n in atTop, approximationEnergy n (V n) (T n) ≤
      (n : ℝ) / (25600000 * (1 + Real.log (n : ℝ))^2))
    (hPrefix : ∀ᶠ n in atTop, prefixEnergy (V n) (W n) ≤ energyUnit n)
    (hResidual : ∀ᶠ n in atTop, residualEnergy (M n) n (W n) ≤ energyUnit n) :
    ∀ᶠ n in atTop, ∀ y : ℝ,
      y * (∫ t in (0 : ℝ)..1, (shortBand n y (T n)).indicator (fun _ => (1 : ℝ)) t) ≤
        (n : ℝ) / (3200000 * (1 + Real.log (n : ℝ))^2) := by
  have hPole := eventually_poleEnergy_le M (by norm_num : 0 < (1 / 256000000 : ℝ))
  filter_upwards [hPole, hApprox, hPrefix, hResidual] with n hp ha hu hr
  intro y
  have hp' : poleEnergy (M n) n ≤ energyUnit n := hp.trans_eq (by
    unfold energyUnit
    simp only [div_mul_eq_div_div]
    ring)
  have ha' : approximationEnergy n (V n) (T n) ≤ 10 * energyUnit n := ha.trans_eq (by
    unfold energyUnit
    simp only [div_mul_eq_div_div]
    ring)
  have hw := shortEnergy_le_from_arcs (M n) n (hW n)
  have hv := shortEnergy_le_from_prefix n (hV n) (hW n)
  calc
    _ ≤ 4 * (approximationEnergy n (V n) (T n) + shortEnergy n (V n)) :=
      short_band_le_from_energies n y (hT n) (hV n)
    _ ≤ 80 * energyUnit n := by linarith only [hp', ha', hu, hr, hw, hv]
    _ = _ := by
      unfold energyUnit
      simp only [div_mul_eq_div_div]
      ring

end

end PacketFixedWindowPole
end

section
open scoped BigOperators ComplexConjugate

set_option maxHeartbeats 2500000 in
private noncomputable def parsevalPhase (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

namespace Conjectures.Goldbach

set_option maxHeartbeats 2500000 in
theorem ContinuousParseval :
    let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (w : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (w k:ℂ)*E ((k:ℝ)*t)); ∀ n w, intervalIntegral (fun t => ‖S n w t‖^2) (0:ℝ) 1 MeasureTheory.volume = Finset.sum (Finset.range (n+1)) (fun k => (w k)^2) := by
  dsimp only
  intro n w
  let T := Finset.range (n + 1)
  let S : ℝ → ℂ := fun t => ∑ k ∈ T, (w k : ℂ) * parsevalPhase ((k : ℝ) * t)
  let z : ℝ → ℂ := fun t => ∑ k ∈ T, ∑ j ∈ T,
    ((w k : ℂ) * (w j : ℂ)) * parsevalPhase (((j : ℝ) - (k : ℝ)) * t)
  change intervalIntegral (fun t => ‖S t‖ ^ 2) (0 : ℝ) 1 MeasureTheory.volume = _
  have hphase_mul : ∀ x y : ℝ, parsevalPhase (x + y) = parsevalPhase x * parsevalPhase y := by
    intro x y
    unfold parsevalPhase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hphase_cont : Continuous parsevalPhase := by
    unfold parsevalPhase
    fun_prop
  have hphase_exp : ∀ m : ℤ, Complex.exp (2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I) = 1 := by
    intro m
    have h : 2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I =
        (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
    rw [h, Complex.exp_int_mul_two_pi_mul_I]
  have hphase_one : ∀ m : ℤ, parsevalPhase (m : ℝ) = 1 := by
    intro m
    unfold parsevalPhase
    have h : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) =
        2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h, hphase_exp m]
  have hphase_conj : ∀ x : ℝ, conj (parsevalPhase x) = parsevalPhase (-x) := by
    intro x
    unfold parsevalPhase
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have horth : ∀ m : ℤ, intervalIntegral (fun t : ℝ => parsevalPhase ((m : ℝ) * t))
      (0 : ℝ) 1 MeasureTheory.volume = if m = 0 then 1 else 0 := by
    intro m
    have hrewrite : intervalIntegral (fun t : ℝ => parsevalPhase ((m : ℝ) * t))
        (0 : ℝ) 1 MeasureTheory.volume =
        ∫ t in (0 : ℝ)..1, Complex.exp ((((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) * (t : ℂ)) := by
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      unfold parsevalPhase
      congr 1
      push_cast
      ring
    rw [hrewrite]
    by_cases hm : m = 0
    · subst hm
      simp
    · have hmr : (m : ℝ) ≠ 0 := by
        intro hzero
        exact hm (by exact_mod_cast hzero)
      have h1 : (2 * Real.pi * (m : ℝ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hmr
      have hc : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) ≠ 0 := by
        have h2 : ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) ≠ 0 := by
          simpa [Complex.ofReal_eq_zero] using h1
        exact mul_ne_zero h2 Complex.I_ne_zero
      have hval : Complex.exp ((((2 * Real.pi * (m : ℝ) : ℝ) : ℂ)) * Complex.I) = 1 := by
        have hone := hphase_one m
        simpa only [parsevalPhase] using hone
      rw [integral_exp_mul_complex hc]
      simp [hphase_exp m, hm]
  have hint_single : ∀ (c : ℂ) (a : ℝ),
      IntervalIntegrable (fun t : ℝ => c * parsevalPhase (a * t)) MeasureTheory.volume (0 : ℝ) 1 := by
    intro c a
    exact (continuous_const.mul (hphase_cont.comp (by fun_prop))).intervalIntegrable (0 : ℝ) 1
  have hpoint : ∀ t : ℝ, (Complex.normSq (S t) : ℂ) = z t := by
    intro t
    rw [Complex.normSq_eq_conj_mul_self]
    dsimp only [S, z]
    rw [map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro j hj
    simp only [map_mul, Complex.conj_ofReal, hphase_conj]
    have hmul : parsevalPhase (-((k : ℝ) * t)) * parsevalPhase ((j : ℝ) * t) =
        parsevalPhase (((j : ℝ) - (k : ℝ)) * t) := by
      rw [← hphase_mul]
      congr 1
      ring
    calc
      ((w k : ℂ) * parsevalPhase (-((k : ℝ) * t))) *
          ((w j : ℂ) * parsevalPhase ((j : ℝ) * t)) =
          ((w k : ℂ) * (w j : ℂ)) *
            (parsevalPhase (-((k : ℝ) * t)) * parsevalPhase ((j : ℝ) * t)) := by ring
      _ = ((w k : ℂ) * (w j : ℂ)) * parsevalPhase (((j : ℝ) - (k : ℝ)) * t) := by
        rw [hmul]
  have hint_z : IntervalIntegrable z MeasureTheory.volume (0 : ℝ) 1 := by
    dsimp only [z]
    exact (continuous_finsetSum _ (fun k _ => continuous_finsetSum _
      (fun j _ => continuous_const.mul (hphase_cont.comp (by fun_prop))))).intervalIntegrable (0 : ℝ) 1
  have hmain : intervalIntegral z (0 : ℝ) 1 MeasureTheory.volume =
      ((∑ k ∈ T, (w k) ^ 2 : ℝ) : ℂ) := by
    dsimp only [z]
    have houter (k : ℕ) (hk : k ∈ T) : IntervalIntegrable (fun t : ℝ => ∑ j ∈ T,
        ((w k : ℂ) * (w j : ℂ)) * parsevalPhase (((j : ℝ) - (k : ℝ)) * t))
        MeasureTheory.volume (0 : ℝ) 1 := by
      exact (continuous_finsetSum _ (fun j _ => continuous_const.mul
        (hphase_cont.comp (by fun_prop)))).intervalIntegrable (0 : ℝ) 1
    rw [intervalIntegral.integral_finsetSum houter]
    have hstep : ∀ k ∈ T, intervalIntegral (fun t : ℝ => ∑ j ∈ T,
        ((w k : ℂ) * (w j : ℂ)) * parsevalPhase (((j : ℝ) - (k : ℝ)) * t))
        (0 : ℝ) 1 MeasureTheory.volume = ∑ j ∈ T,
        ((w k : ℂ) * (w j : ℂ)) * (if ((j : ℤ) - (k : ℤ)) = 0 then 1 else 0) := by
      intro k hk
      rw [intervalIntegral.integral_finsetSum (fun j _ =>
        hint_single ((w k : ℂ) * (w j : ℂ)) (((j : ℝ) - (k : ℝ))))]
      apply Finset.sum_congr rfl
      intro j hj
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hm : ((j : ℝ) - (k : ℝ)) = (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) := by
        push_cast
        ring
      simp_rw [hm]
      rw [horth]
    calc
      (∑ k ∈ T, intervalIntegral (fun t : ℝ => ∑ j ∈ T,
          ((w k : ℂ) * (w j : ℂ)) * parsevalPhase (((j : ℝ) - (k : ℝ)) * t))
          (0 : ℝ) 1 MeasureTheory.volume) =
          ∑ k ∈ T, ∑ j ∈ T, ((w k : ℂ) * (w j : ℂ)) *
            (if ((j : ℤ) - (k : ℤ)) = 0 then 1 else 0) := Finset.sum_congr rfl hstep
      _ = ((∑ k ∈ T, (w k) ^ 2 : ℝ) : ℂ) := by
        push_cast
        simp only [sub_eq_zero, Int.ofNat_inj]
        apply Finset.sum_congr rfl
        intro k hk
        simp [hk, pow_two]
  have hre : intervalIntegral (fun t => (z t).re) (0 : ℝ) 1 MeasureTheory.volume =
      (intervalIntegral z (0 : ℝ) 1 MeasureTheory.volume).re := by
    rw [intervalIntegral.intervalIntegral_eq_integral_uIoc,
      intervalIntegral.intervalIntegral_eq_integral_uIoc]
    simp only [show (0 : ℝ) ≤ 1 by norm_num, ite_true, one_smul]
    exact integral_re hint_z.def'
  calc
    intervalIntegral (fun t => ‖S t‖ ^ 2) (0 : ℝ) 1 MeasureTheory.volume =
        intervalIntegral (fun t => (z t).re) (0 : ℝ) 1 MeasureTheory.volume := by
      apply intervalIntegral.integral_congr
      intro t ht
      have hp := congrArg Complex.re (hpoint t)
      simpa only [Complex.ofReal_re, Complex.normSq_eq_norm_sq] using hp
    _ = (intervalIntegral z (0 : ℝ) 1 MeasureTheory.volume).re := hre
    _ = ∑ k ∈ T, (w k) ^ 2 := by rw [hmain]; exact Complex.ofReal_re _

end Conjectures.Goldbach
end

section
open Filter Finset MeasureTheory
open scoped BigOperators Interval Topology

namespace PacketFixedWindowPole

noncomputable section

set_option maxHeartbeats 2500000 in
def prefixCut (n : ℕ) : ℕ := ⌈(n : ℝ)^(99 / 100 : ℝ)⌉₊

set_option maxHeartbeats 2500000 in
theorem rpow_le_prefixCut (n : ℕ) : (n : ℝ)^(99 / 100 : ℝ) ≤ (prefixCut n : ℝ) :=
  Nat.le_ceil _

set_option maxHeartbeats 2500000 in
theorem prefixCut_le {n : ℕ} (hn : 1 ≤ n) : prefixCut n ≤ n := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  apply Nat.ceil_le.mpr
  calc
    _ ≤ (n : ℝ)^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
    _ = _ := Real.rpow_one _

set_option maxHeartbeats 2500000 in
def vonMangoldtPolynomial (n : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), (ArithmeticFunction.vonMangoldt k : ℂ) *
    polePhase ((k : ℝ) * t)

set_option maxHeartbeats 2500000 in
def vonMangoldtTail (M n : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.Ioc M n, (ArithmeticFunction.vonMangoldt k : ℂ) * polePhase ((k : ℝ) * t)

set_option maxHeartbeats 2500000 in
theorem vonMangoldtPolynomial_continuous (n : ℕ) : Continuous (vonMangoldtPolynomial n) := by
  unfold vonMangoldtPolynomial polePhase
  fun_prop

set_option maxHeartbeats 2500000 in
theorem vonMangoldtTail_continuous (M n : ℕ) : Continuous (vonMangoldtTail M n) := by
  unfold vonMangoldtTail polePhase
  fun_prop

set_option maxHeartbeats 2500000 in
theorem vonMangoldtPolynomial_sub_tail {M n : ℕ} (hMn : M ≤ n) (t : ℝ) :
    vonMangoldtPolynomial n t - vonMangoldtTail M n t = vonMangoldtPolynomial M t := by
  have hSubset : Finset.range (M + 1) ⊆ Finset.range (n + 1) :=
    Finset.range_mono (Nat.add_le_add_right hMn 1)
  have hSdiff : Finset.range (n + 1) \ Finset.range (M + 1) = Finset.Ioc M n := by
    ext k
    simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ioc]
    omega
  have h := Finset.sum_sdiff
    (f := fun k => (ArithmeticFunction.vonMangoldt k : ℂ) * polePhase ((k : ℝ) * t)) hSubset
  rw [hSdiff] at h
  unfold vonMangoldtPolynomial vonMangoldtTail
  rw [← h, add_sub_cancel_left]

set_option maxHeartbeats 2500000 in
theorem prefixEnergy_le {M n : ℕ} (hMn : M ≤ n) :
    prefixEnergy (vonMangoldtPolynomial n) (vonMangoldtTail M n) ≤
      ((M : ℝ) + 1) * (Real.log (n : ℝ))^2 := by
  unfold prefixEnergy
  simp_rw [vonMangoldtPolynomial_sub_tail hMn]
  have hParseval :
      (∫ t in (0 : ℝ)..1, ‖vonMangoldtPolynomial M t‖^2) =
        ∑ k ∈ Finset.range (M + 1), (ArithmeticFunction.vonMangoldt k)^2 :=
    Conjectures.Goldbach.ContinuousParseval M ArithmeticFunction.vonMangoldt
  rw [hParseval]
  calc
    _ ≤ ∑ _k ∈ Finset.range (M + 1), (Real.log (n : ℝ))^2 := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' : k ≤ n := (Nat.le_of_lt_succ (Finset.mem_range.mp hk)).trans hMn
      apply pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg _ 2
      apply ArithmeticFunction.vonMangoldt_le_log.trans
      by_cases h : k = 0
      · simpa only [h, Nat.cast_zero, Real.log_zero] using Real.log_natCast_nonneg n
      · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h)
          (by exact_mod_cast hk')
    _ = _ := by simp [nsmul_eq_mul]

set_option maxHeartbeats 2500000 in
theorem eventually_prefixEnergy_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      prefixEnergy (vonMangoldtPolynomial n) (vonMangoldtTail (prefixCut n) n) ≤
        ε * (n : ℝ) / (1 + Real.log (n : ℝ))^2 := by
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hSmall := ((isLittleO_log_rpow_rpow_atTop (4 : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 100)).comp_tendsto hNat).bound (by positivity : 0 < ε/12)
  have hLog := (Real.tendsto_log_atTop.comp hNat).eventually_ge_atTop (1 : ℝ)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hLog, hSmall] with n hn hlog hs
  let x : ℝ := n
  have hx : 1 ≤ x := by dsimp only [x]; exact_mod_cast hn
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hlog' : 1 ≤ Real.log x := hlog
  have hMn := prefixCut_le hn
  have hC : (prefixCut n : ℝ) + 1 ≤ 3 * x^(99 / 100 : ℝ) := by
    have hCeil : (prefixCut n : ℝ) < x^(99 / 100 : ℝ) + 1 :=
      Nat.ceil_lt_add_one (Real.rpow_nonneg hx₀.le _)
    linarith only [hCeil, Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 99 / 100)]
  have hs' : (Real.log x)^4 ≤ (ε/12) * x^(1 / 100 : ℝ) := by
    have h : |(Real.log x)^(4 : ℝ)| ≤ (ε/12) * x^(1 / 100 : ℝ) := by
      simpa only [Function.comp_apply, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg hx₀.le (1 / 100 : ℝ)), x] using hs
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    exact (le_abs_self _).trans h
  have hLogSq : (1 + Real.log x)^2 ≤ (2 * Real.log x)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hlog']) 2
  apply (le_div_iff₀ (by positivity : 0 < (1 + Real.log x)^2)).mpr
  calc
    _ ≤ (((prefixCut n : ℝ) + 1) * (Real.log x)^2) * (1 + Real.log x)^2 :=
      mul_le_mul_of_nonneg_right (prefixEnergy_le hMn) (sq_nonneg _)
    _ ≤ (3 * x^(99 / 100 : ℝ) * (Real.log x)^2) * (2 * Real.log x)^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hC (sq_nonneg _)) hLogSq (sq_nonneg _) (by positivity)
    _ = 12 * (Real.log x)^4 * x^(99 / 100 : ℝ) := by ring
    _ ≤ (12 * ((ε/12) * x^(1 / 100 : ℝ))) * x^(99 / 100 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs' (by norm_num)) (by positivity)
    _ = ε * x := by
      rw [show (12 : ℝ) * (ε/12 * x^(1 / 100 : ℝ)) * x^(99 / 100 : ℝ) =
          ε * (x^(1 / 100 : ℝ) * x^(99 / 100 : ℝ)) by ring, ← Real.rpow_add hx₀,
          show (1 / 100 : ℝ) + 99 / 100 = 1 by norm_num, Real.rpow_one]

set_option maxHeartbeats 2500000 in
theorem eventually_short_band_for_tail (T : ℕ → ℝ → ℂ)
    (hT : ∀ n, Continuous (T n))
    (hApprox : ∀ᶠ n in atTop, approximationEnergy n (vonMangoldtPolynomial n) (T n) ≤
      (n : ℝ) / (25600000 * (1 + Real.log (n : ℝ))^2))
    (hResidual : ∀ᶠ n in atTop,
      residualEnergy (prefixCut n) n (vonMangoldtTail (prefixCut n) n) ≤ energyUnit n) :
    ∀ᶠ n in atTop, ∀ y : ℝ,
      y * (∫ t in (0 : ℝ)..1, (shortBand n y (T n)).indicator (fun _ => (1 : ℝ)) t) ≤
        (n : ℝ) / (3200000 * (1 + Real.log (n : ℝ))^2) := by
  have hPrefix := eventually_prefixEnergy_le (by norm_num : 0 < (1 / 256000000 : ℝ))
  have hPrefix' : ∀ᶠ n in atTop,
      prefixEnergy (vonMangoldtPolynomial n) (vonMangoldtTail (prefixCut n) n) ≤ energyUnit n := by
    filter_upwards [hPrefix] with n hn
    exact hn.trans_eq (by unfold energyUnit; simp only [div_mul_eq_div_div]; ring)
  exact eventually_short_band prefixCut T vonMangoldtPolynomial (fun n => vonMangoldtTail (prefixCut n) n)
    hT vonMangoldtPolynomial_continuous (fun n => vonMangoldtTail_continuous (prefixCut n) n)
    hApprox hPrefix' hResidual

end

end PacketFixedWindowPole
end

section
open Filter Finset MeasureTheory
open scoped BigOperators Interval Topology

namespace PacketFixedWindowPole

noncomputable section

set_option maxHeartbeats 2500000 in
def frozenLongPrimeWeight (n m : ℕ) : ℝ :=
  let U : ℕ := ⌊(n : ℝ)^(1 / 16 : ℝ)⌋₊
  ∑ a ∈ m.divisors with U < a ∧ U < m / a,
    (∑ d ∈ a.divisors with U < d, (ArithmeticFunction.moebius d : ℝ)) *
      if Nat.Prime (m / a) ∧ n.sqrt < m / a then Real.log (m / a : ℕ) else 0

set_option maxHeartbeats 2500000 in
def frozenLongPrime (n : ℕ) (t : ℝ) : ℂ :=
  ∑ m ∈ Finset.range (n + 1), (frozenLongPrimeWeight n m : ℂ) * polePhase ((m : ℝ) * t)

set_option maxHeartbeats 2500000 in
theorem frozenLongPrime_continuous (n : ℕ) : Continuous (frozenLongPrime n) := by
  unfold frozenLongPrime polePhase
  fun_prop

set_option maxHeartbeats 2500000 in
theorem eventually_frozen_approximation :
    ∀ᶠ n in atTop, approximationEnergy n (vonMangoldtPolynomial n) (frozenLongPrime n) ≤
      (n : ℝ) / (25600000 * (1 + Real.log (n : ℝ))^2) := by
  obtain ⟨N, hN⟩ := Conjectures.Cuts.Task9d7ebeec1c1fcebc900d68f7
  filter_upwards [eventually_ge_atTop N] with n hn
  exact hN n hn

set_option maxHeartbeats 2500000 in
theorem eventually_frozen_short_band
    (hResidual : ∀ᶠ n in atTop,
      residualEnergy (prefixCut n) n (vonMangoldtTail (prefixCut n) n) ≤ energyUnit n) :
    ∀ᶠ n in atTop, ∀ y : ℝ,
      y * (∫ t in (0 : ℝ)..1, (shortBand n y (frozenLongPrime n)).indicator (fun _ => (1 : ℝ)) t) ≤
        (n : ℝ) / (3200000 * (1 + Real.log (n : ℝ))^2) :=
  eventually_short_band_for_tail frozenLongPrime frozenLongPrime_continuous
    eventually_frozen_approximation hResidual

set_option maxHeartbeats 2500000 in
def frozenLevel (n j : ℕ) : ℝ :=
  (2 : ℝ)^j * ((n : ℝ) * (1 + Real.log (n : ℝ))^4)

set_option maxHeartbeats 2500000 in
theorem frozen_task_from_short_and_remainder
    (hResidual : ∀ᶠ n in atTop,
      residualEnergy (prefixCut n) n (vonMangoldtTail (prefixCut n) n) ≤ energyUnit n)
    (hRemainder : ∀ᶠ n in atTop, Even n → ∀ j : ℕ,
      2601 * packetLength n < 10000 * j →
      frozenLevel n j < (n : ℝ)^(1601 / 1000 : ℝ) →
      frozenLevel n j * (∫ t in (0 : ℝ)..1,
        (frozenBand n (frozenLevel n j) (frozenLongPrime n) \ shortArcs n).indicator
          (fun _ => (1 : ℝ)) t) ≤ (n : ℝ) / (3200000 * (1 + Real.log (n : ℝ))^2)) :
    ∃ N : ℕ, ∀ n ≥ N, Even n → ∀ j : ℕ,
      2601 * packetLength n < 10000 * j →
      frozenLevel n j < (n : ℝ)^(1601 / 1000 : ℝ) →
      frozenLevel n j * (∫ t in (0 : ℝ)..1,
        (frozenBand n (frozenLevel n j) (frozenLongPrime n)).indicator (fun _ => (1 : ℝ)) t) ≤
          (n : ℝ) / (1600000 * (1 + Real.log (n : ℝ))^2) := by
  apply eventually_atTop.mp
  filter_upwards [eventually_frozen_short_band hResidual, hRemainder] with n hShort hRem
  intro he j hj hLevel
  exact frozen_band_le_from_split n (frozenLevel n j) (frozenLongPrime_continuous n)
    (hShort (frozenLevel n j)) (hRem he j hj hLevel)


end

end PacketFixedWindowPole
end

section
section

open Finset MeasureTheory Filter
open scoped BigOperators Interval Topology

namespace PacketFixedWindowPole

noncomputable section

set_option maxHeartbeats 2500000 in
def compactOrdinaryCap (n : ℕ) : ℕ :=
  max ((Nat.log 2 (n + 2))^4) (previousWideCap n)

set_option maxHeartbeats 2500000 in
def compactFrozenBand (n : ℕ) (y : ℝ) (T : ℝ → ℂ) : Set ℝ :=
  ({t : ℝ | (1 / 2 : ℝ) < resonanceValue n t ∧ y / 2 < ‖T t‖^2 ∧
    ‖T t‖^2 ≤ 4 * y} \ ordinaryArcs n (compactOrdinaryCap n)) \ excludedMixedArcs n

set_option maxHeartbeats 2500000 in
theorem ordinaryArcs_mono {n P Q : ℕ} (hPQ : P ≤ Q) :
    ordinaryArcs n P ⊆ ordinaryArcs n Q := by
  intro t ht
  obtain ⟨q, a, hq, hp, ha, hc, hr⟩ := ht
  have hR : (P : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hPQ
  exact ⟨q, a, hq, hp.trans hPQ, ha, hc,
    hr.trans (div_le_div_of_nonneg_right hR (by positivity))⟩

set_option maxHeartbeats 2500000 in
theorem compactFrozenBand_eq {n : ℕ} (hn : 1 ≤ n) (y : ℝ) (T : ℝ → ℂ) :
    compactFrozenBand n y T = frozenBand n y T := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hQpos : 1 ≤ gridCutoff n := by
    have h : 1 ≤ Nat.log 2 (n + 2) := Nat.log_pos (by decide) (by omega)
    simpa only [gridCutoff, one_pow] using pow_le_pow_left' h 2
  have hQle : gridCutoff n ≤ (gridCutoff n)^2 := by
    simpa only [pow_two, mul_one] using Nat.mul_le_mul_left (gridCutoff n) hQpos
  have hPle : ⌊(n : ℝ)^(2/7 : ℝ)⌋₊ ≤ previousWideCap n :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num))
  have hGrid : (Nat.log 2 (n + 2))^4 = (gridCutoff n)^2 := by
    dsimp only [gridCutoff]
    ring
  have hOrd : ordinaryArcs n (compactOrdinaryCap n) =
      ordinaryArcs n ((gridCutoff n)^2) ∪ ordinaryArcs n (previousWideCap n) := by
    unfold compactOrdinaryCap
    rw [hGrid]
    rcases le_total ((gridCutoff n)^2) (previousWideCap n) with h | h
    · rw [max_eq_right h, Set.union_eq_right.mpr (ordinaryArcs_mono h)]
    · rw [max_eq_left h, Set.union_eq_left.mpr (ordinaryArcs_mono h)]
  ext t
  have h₁ : t ∈ ordinaryArcs n (gridCutoff n) → t ∈ ordinaryArcs n ((gridCutoff n)^2) :=
    fun ht => ordinaryArcs_mono hQle ht
  have h₂ : t ∈ ordinaryArcs n ⌊(n : ℝ)^(2/7 : ℝ)⌋₊ →
      t ∈ ordinaryArcs n (previousWideCap n) := fun ht => ordinaryArcs_mono hPle ht
  symm
  change (((((t ∉ ordinaryArcs n (gridCutoff n) ∧ (1 / 2 : ℝ) < resonanceValue n t ∧
    t ∉ ordinaryArcs n ((gridCutoff n)^2)) ∧ t ∉ ordinaryArcs n ⌊(n : ℝ)^(2/7 : ℝ)⌋₊) ∧
      (y / 2 < ‖T t‖^2 ∧ ‖T t‖^2 ≤ 4 * y)) ∧ t ∉ ordinaryArcs n (previousWideCap n)) ∧
      t ∉ excludedMixedArcs n) ↔
        (((1 / 2 : ℝ) < resonanceValue n t ∧ y / 2 < ‖T t‖^2 ∧ ‖T t‖^2 ≤ 4 * y) ∧
          t ∉ ordinaryArcs n (compactOrdinaryCap n)) ∧ t ∉ excludedMixedArcs n
  rw [hOrd]
  constructor
  · rintro ⟨⟨⟨⟨⟨_, hCos, hGrid⟩, _⟩, hLower, hUpper⟩, hOld⟩, hMixed⟩
    refine ⟨⟨⟨hCos, hLower, hUpper⟩, ?_⟩, hMixed⟩
    intro ht
    change t ∈ ordinaryArcs n ((gridCutoff n)^2) ∨ t ∈ ordinaryArcs n (previousWideCap n) at ht
    exact ht.elim hGrid hOld
  · rintro ⟨⟨⟨hCos, hLower, hUpper⟩, hUnion⟩, hMixed⟩
    have hGrid : t ∉ ordinaryArcs n ((gridCutoff n)^2) :=
      fun ht => hUnion (Set.mem_union_left _ ht)
    have hOld : t ∉ ordinaryArcs n (previousWideCap n) :=
      fun ht => hUnion (Set.mem_union_right _ ht)
    exact ⟨⟨⟨⟨⟨fun ht => hGrid (h₁ ht), hCos, hGrid⟩, fun ht => hOld (h₂ ht)⟩,
      hLower, hUpper⟩, hOld⟩, hMixed⟩

set_option maxHeartbeats 2500000 in
theorem eventually_compact_short_band
    (hShort : ∀ᶠ n in atTop, ∀ y : ℝ,
      y * (∫ t in (0 : ℝ)..1, (shortBand n y (frozenLongPrime n)).indicator (fun _ => (1 : ℝ)) t) ≤
        (n : ℝ) / (3200000 * (1 + Real.log (n : ℝ))^2)) :
    ∀ᶠ n in atTop, ∀ y : ℝ,
      y * (∫ t in (0 : ℝ)..1,
        (compactFrozenBand n y (frozenLongPrime n) ∩ shortArcs n).indicator (fun _ => (1 : ℝ)) t) ≤
          (n : ℝ) / (3200000 * (1 + Real.log (n : ℝ))^2) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), hShort] with n hn hb
  intro y
  rw [compactFrozenBand_eq hn]
  exact hb y

end

end PacketFixedWindowPole

end
end

section
section

open Finset Filter
open PacketFixedWindowPole (shortCap shortRadius)
open scoped Topology

noncomputable section

namespace PacketFixedWindowBands

set_option maxHeartbeats 2500000 in
def bandIndices (n : ℕ) : Finset ℕ :=
  range (Nat.log 2 (shortCap n) + 1)

set_option maxHeartbeats 2500000 in
def bandModuli (n k : ℕ) : Finset ℕ :=
  (Icc 1 (shortCap n)).filter fun q => Nat.log 2 q = k

set_option maxHeartbeats 2500000 in
def bandCap (n k : ℕ) : ℕ :=
  min (shortCap n) (2^(k+1))

set_option maxHeartbeats 2500000 in
def windowLength (n Q : ℕ) : ℕ :=
  ⌈max ((n : ℝ)^(7/20 : ℝ)) ((n : ℝ)^(1/5 : ℝ) * (Q : ℝ)^2)⌉₊

set_option maxHeartbeats 2500000 in
def bandWindow (n k : ℕ) : ℕ :=
  windowLength n (bandCap n k)

set_option maxHeartbeats 2500000 in
def windowRadius (n k : ℕ) : ℝ :=
  1 / (6 * (bandWindow n k : ℝ))

set_option maxHeartbeats 2500000 in
theorem shortCap_positive {n : ℕ} (hn : 1 ≤ n) : 1 ≤ shortCap n := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold shortCap
  apply Nat.le_floor
  rw [Nat.cast_one]
  exact Real.one_le_rpow hnR (by norm_num)

set_option maxHeartbeats 2500000 in
theorem shortCap_le_power (n : ℕ) : (shortCap n : ℝ) ≤ (n : ℝ)^(3/10 : ℝ) := by
  unfold shortCap
  exact Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)

set_option maxHeartbeats 2500000 in
theorem shortCap_le_n {n : ℕ} (hn : 1 ≤ n) : shortCap n ≤ n := by
  have hOne : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold shortCap
  apply Nat.floor_le_of_le
  exact (Real.rpow_le_rpow_of_exponent_le hOne (by norm_num : (3/10 : ℝ) ≤ 1)).trans_eq
    (Real.rpow_one (n : ℝ))

set_option maxHeartbeats 2500000 in
theorem band_index_mem {n q : ℕ} (hq : q ∈ Icc 1 (shortCap n)) :
    Nat.log 2 q ∈ bandIndices n :=
  mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Icc.mp hq).2))

set_option maxHeartbeats 2500000 in
theorem bandCap_ge_one {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : 1 ≤ bandCap n k :=
  le_min (shortCap_positive hn) (pow_pos (by decide : 0 < (2 : ℕ)) (k+1))

set_option maxHeartbeats 2500000 in
theorem bandCap_le_shortCap (n k : ℕ) : bandCap n k ≤ shortCap n := min_le_left _ _

set_option maxHeartbeats 2500000 in
theorem bandCap_le_power (n k : ℕ) : (bandCap n k : ℝ) ≤ (n : ℝ)^(3/10 : ℝ) :=
  (Nat.cast_le.mpr (bandCap_le_shortCap n k)).trans (shortCap_le_power n)

set_option maxHeartbeats 2500000 in
theorem bandCap_le_two_power (n k : ℕ) : (bandCap n k : ℝ) ≤ 2 * (n : ℝ)^(3/10 : ℝ) :=
  (bandCap_le_power n k).trans (le_mul_of_one_le_left (by positivity) (by norm_num))

set_option maxHeartbeats 2500000 in
theorem bandCap_sq_le_n {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : bandCap n k ^ 2 ≤ n := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hReal : (bandCap n k : ℝ)^2 ≤ n := calc
    _ ≤ ((n : ℝ)^(3/10 : ℝ))^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (bandCap_le_power n k) 2
    _ = (n : ℝ)^(3/5 : ℝ) := by
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
      norm_num
    _ ≤ (n : ℝ)^((1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
    _ = _ := Real.rpow_one _
  exact_mod_cast hReal

set_option maxHeartbeats 2500000 in
theorem band_modulus_geometry {n k q : ℕ} (hq : q ∈ bandModuli n k) :
    1 ≤ q ∧ q ≤ bandCap n k ∧ bandCap n k ≤ 2*q := by
  obtain ⟨hqAll,hk⟩ := mem_filter.mp hq
  obtain ⟨hq1,hqCap⟩ := mem_Icc.mp hqAll
  have hq0 : 0 < q := hq1
  have hUpper := Nat.lt_pow_succ_log_self (by decide : 1 < 2) q
  have hLower := Nat.pow_log_le_self 2 hq0.ne'
  rw [hk] at hUpper hLower
  refine ⟨hq1, le_min hqCap hUpper.le, ?_⟩
  calc
    _ ≤ 2^(k+1) := min_le_right _ _
    _ = 2 * 2^k := by rw [pow_succ']
    _ ≤ _ := Nat.mul_le_mul_left _ hLower

set_option maxHeartbeats 2500000 in
theorem bandModuli_subset_cap (n k : ℕ) : bandModuli n k ⊆ Icc 1 (bandCap n k) := by
  intro q hq
  exact mem_Icc.mpr ⟨(band_modulus_geometry hq).1,(band_modulus_geometry hq).2.1⟩

set_option maxHeartbeats 2500000 in
theorem windowLength_lower (n Q : ℕ) :
    (n : ℝ)^(7/20 : ℝ) ≤ (windowLength n Q : ℝ) ∧
      (n : ℝ)^(1/5 : ℝ) * (Q : ℝ)^2 ≤ (windowLength n Q : ℝ) := by
  unfold windowLength
  exact ⟨(le_max_left _ _).trans (Nat.le_ceil _),(le_max_right _ _).trans (Nat.le_ceil _)⟩

set_option maxHeartbeats 2500000 in
theorem windowLength_positive {n : ℕ} (hn : 1 ≤ n) (Q : ℕ) : 0 < windowLength n Q := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h := (Real.one_le_rpow hn' (show (0 : ℝ) ≤ 7/20 by norm_num)).trans
    (windowLength_lower n Q).1
  exact_mod_cast (zero_lt_one.trans_le h)

set_option maxHeartbeats 2500000 in
theorem bandWindow_positive {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : 0 < bandWindow n k :=
  windowLength_positive hn (bandCap n k)

set_option maxHeartbeats 2500000 in
theorem windowRadius_nonneg (n k : ℕ) : 0 ≤ windowRadius n k := by
  unfold windowRadius
  positivity

set_option maxHeartbeats 2500000 in
theorem windowLength_le_two_four_fifths {n Q : ℕ} (hn : 1 ≤ n)
    (hQ : (Q : ℝ) ≤ (n : ℝ)^(3/10 : ℝ)) :
    (windowLength n Q : ℝ) ≤ 2 * (n : ℝ)^(4/5 : ℝ) := by
  let x : ℝ := n
  let H := max (x^(7/20 : ℝ)) (x^(1/5 : ℝ) * (Q : ℝ)^2)
  have hx : 1 ≤ x := by dsimp only [x]; exact_mod_cast hn
  have hx0 := zero_lt_one.trans_le hx
  have hQsq : (Q : ℝ)^2 ≤ x^(3/5 : ℝ) := calc
    _ ≤ (x^(3/10 : ℝ))^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ 2
    _ = _ := by rw [← Real.rpow_mul_natCast hx0.le]; norm_num
  have hH : H ≤ x^(4/5 : ℝ) := by
    apply max_le (Real.rpow_le_rpow_of_exponent_le hx (by norm_num))
    calc
      _ ≤ x^(1/5 : ℝ) * x^(3/5 : ℝ) :=
        mul_le_mul_of_nonneg_left hQsq (Real.rpow_nonneg hx0.le _)
      _ = _ := by rw [← Real.rpow_add hx0]; norm_num
  have hH0 : 0 ≤ H := (Real.rpow_nonneg hx0.le _).trans (le_max_left _ _)
  have hCeil := Nat.ceil_lt_add_one hH0
  have hPowerOne : 1 ≤ x^(4/5 : ℝ) := Real.one_le_rpow hx (by norm_num)
  change ((⌈H⌉₊ : ℕ) : ℝ) ≤ 2 * x^(4/5 : ℝ)

  linarith only [hCeil,hH,hPowerOne]

set_option maxHeartbeats 2500000 in
theorem bandWindow_le_two_four_fifths {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (bandWindow n k : ℝ) ≤ 2 * (n : ℝ)^(4/5 : ℝ) :=
  windowLength_le_two_four_fifths hn (bandCap_le_power n k)

set_option maxHeartbeats 2500000 in
theorem bandCap_sq_le_power (n k : ℕ) :
    (bandCap n k : ℝ)^2 ≤ (n : ℝ)^(3/5 : ℝ) := by
  calc
    _ ≤ ((n : ℝ)^(3/10 : ℝ))^2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (bandCap_le_power n k) 2
    _ = _ := by rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]; norm_num

set_option maxHeartbeats 2500000 in
theorem windowRadius_mul_bandCap_sq_le {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    windowRadius n k * (bandCap n k : ℝ)^2 ≤ 1 / (6 * (n : ℝ)^(1/5 : ℝ)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  have hh : (0 : ℝ) < bandWindow n k := by exact_mod_cast bandWindow_positive hn k
  have hLower : (n : ℝ)^(1/5 : ℝ) * (bandCap n k : ℝ)^2 ≤ (bandWindow n k : ℝ) :=
    (windowLength_lower n (bandCap n k)).2
  calc
    _ = (bandCap n k : ℝ)^2 / (6 * (bandWindow n k : ℝ)) := by unfold windowRadius; ring
    _ ≤ _ :=
      (div_le_div_iff₀ (show 0 < 6 * (bandWindow n k : ℝ) by positivity)
        (show 0 < 6 * (n : ℝ)^(1/5 : ℝ) by positivity)).2 (by nlinarith only [hLower])


set_option maxHeartbeats 2500000 in
theorem shortRadius_le_bandWindow {n k q : ℕ} (hn : 1 ≤ n) (hq : q ∈ bandModuli n k) :
    shortRadius n q ≤ windowRadius n k := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hQ : (bandCap n k : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast (band_modulus_geometry hq).2.2
  exact PacketFixedWindowGeometry.selected_radius_le_window hnR (Nat.cast_nonneg _) hQ

set_option maxHeartbeats 2500000 in
theorem band_density_base_le {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {X : ℝ} (hX : X ≤ n) :
    (bandCap n k : ℝ)^2 * X / (bandWindow n k : ℝ) ≤ (n : ℝ)^(4/5 : ℝ) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hh : (0 : ℝ) < bandWindow n k := by exact_mod_cast windowLength_positive hn (bandCap n k)
  exact PacketFixedWindowGeometry.density_base_le hnR hX hh (windowLength_lower n (bandCap n k)).2

set_option maxHeartbeats 2500000 in
theorem band_squared_error_scale_le {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (bandCap n k : ℝ)^2 * (n : ℝ)^(1/2 : ℝ) / (bandWindow n k : ℝ)^2 ≤
      (n : ℝ)^(-(1/20 : ℝ)) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact PacketFixedWindowGeometry.squared_error_scale_le hnR (windowLength_lower n (bandCap n k)).1
    (windowLength_lower n (bandCap n k)).2

end PacketFixedWindowBands

end

end

section

open Finset Filter MeasureTheory
open PacketFixedWindowPole (shortCap shortCell shortCell_measurable offsetResidual
  offsetResidual_translate offsetResidual_continuous shortEnergy poleEnergy prefixEnergy residualEnergy)
open PacketFixedWindowPhysical (modulusCost maskedEnergy closedNumerators)
open scoped BigOperators Interval Topology

noncomputable section

namespace PacketFixedWindowBands

set_option maxHeartbeats 2500000 in
def bandCountConstant : ℝ := 1 + (Real.log 2)⁻¹

set_option maxHeartbeats 2500000 in
private theorem bandCountConstant_nonneg : 0 ≤ bandCountConstant := by
  unfold bandCountConstant
  have h : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  positivity

set_option maxHeartbeats 2500000 in
theorem bandIndices_card_le {n : ℕ} (hn : 1 ≤ n) :
    ((bandIndices n).card : ℝ) ≤ bandCountConstant * (1 + Real.log (n : ℝ)) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hLogN := Real.log_nonneg hnR
  have hLog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hPc : 0 < shortCap n := shortCap_positive hn
  have hP : (2 : ℝ)^Nat.log 2 (shortCap n) ≤ (n : ℝ) := by
    exact_mod_cast (Nat.pow_log_le_self 2 hPc.ne').trans (shortCap_le_n hn)
  have hLog := Real.log_le_log (by positivity : 0 < (2 : ℝ)^Nat.log 2 (shortCap n)) hP
  rw [Real.log_pow] at hLog
  have hLogBinary : (Nat.log 2 (shortCap n) : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 :=
    (le_div_iff₀ hLog2).mpr hLog
  rw [div_eq_mul_inv] at hLogBinary
  have hi : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr hLog2.le
  simp only [bandIndices, card_range, Nat.cast_add, Nat.cast_one, bandCountConstant]
  nlinarith only [hLogBinary, hLogN, hi]

set_option maxHeartbeats 2500000 in
private theorem log_add_two_le_log_scale {n : ℕ} (hn : 2 ≤ n) :
    Real.log ((n+2 : ℕ) : ℝ) ≤ 1 + Real.log (n : ℝ) := by
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith only [hn₂]
  have h := Real.log_le_log (by positivity : 0 < ((n+2 : ℕ) : ℝ))
    (show ((n+2 : ℕ) : ℝ) ≤ 2*(n : ℝ) by push_cast; linarith only [hn₂])
  rw [Real.log_mul (by norm_num) hn₀.ne'] at h
  linarith only [h, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

set_option maxHeartbeats 2500000 in
theorem modulusCost_bounds {n P : ℕ} (hn : 2 ≤ n) (hP1 : 1 ≤ P) (hPn : P ≤ n) :
    0 ≤ modulusCost P ∧ modulusCost P ≤ 4*(1+Real.log (n : ℝ))^2 := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hPc : (1 : ℝ) ≤ P := by exact_mod_cast hP1
  have hPlog := Real.log_le_log (zero_lt_one.trans_le hPc) (by exact_mod_cast hPn : (P : ℝ) ≤ n)
  have hP₂ : ((P + 2 : ℕ) : ℝ) ≤ ((n+2 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hPn 2
  have hP₂log := (Real.log_le_log (by positivity) hP₂).trans (log_add_two_le_log_scale hn)
  have hlog₀ := Real.log_nonneg hPc
  have hlog₂ : 0 ≤ Real.log ((P + 2 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ P + 2 by omega))
  have hlogN := Real.log_nonneg hn₁
  unfold modulusCost
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ (4*(1+Real.log (n : ℝ)))*(1+Real.log (n : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hP₂log (by norm_num))
        (add_le_add le_rfl hPlog) (by positivity) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 2500000 in
theorem band_modulusCost_bounds {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    0 ≤ modulusCost (bandCap n k) ∧ modulusCost (bandCap n k) ≤ 4*(1+Real.log (n : ℝ))^2 :=
  modulusCost_bounds hn (bandCap_ge_one (by omega) k) ((bandCap_le_shortCap n k).trans (shortCap_le_n (by omega)))

set_option maxHeartbeats 2500000 in
theorem sum_band_residual_le (n a : ℕ) (hn : 1 ≤ n) (C : ℝ) (hC : 0 ≤ C)
    (Y : ℕ → ℝ)
    (hBand : ∀ k ∈ bandIndices n, Y k ≤ C * (n : ℝ) / (1+Real.log (n : ℝ))^(a+1)) :
    (∑ k ∈ bandIndices n, Y k) ≤ bandCountConstant * C * (n : ℝ) / (1+Real.log (n : ℝ))^a := by
  let L := 1+Real.log (n : ℝ)
  let D := C * (n : ℝ) / L^(a+1)
  have hL : 0 < L := by
    dsimp only [L]
    linarith only [Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n)]
  have hD : 0 ≤ D := div_nonneg (mul_nonneg hC (Nat.cast_nonneg _)) (pow_nonneg hL.le _)
  calc
    _ ≤ ∑ _k ∈ bandIndices n, D := sum_le_sum hBand
    _ = ((bandIndices n).card : ℝ) * D := by simp [nsmul_eq_mul]
    _ ≤ (bandCountConstant * L) * D :=
      mul_le_mul_of_nonneg_right (bandIndices_card_le hn) hD
    _ = _ := by
      change (bandCountConstant * L) * (C * (n : ℝ) / L^(a+1)) =
        bandCountConstant * C * (n : ℝ) / L^a
      rw [pow_succ]
      field_simp [hL.ne'] <;> ring

set_option maxHeartbeats 2500000 in
theorem sum_band_primitive_cost_le (n a : ℕ) (hn : 2 ≤ n) (C : ℝ) (hC : 0 ≤ C)
    (Y : ℕ → ℝ)
    (hBand : ∀ k ∈ bandIndices n, Y k ≤ C * (n : ℝ) / (1+Real.log (n : ℝ))^(a+3)) :
    (∑ k ∈ bandIndices n, 2 * modulusCost (bandCap n k) * Y k) ≤
      8 * bandCountConstant * C * (n : ℝ) / (1+Real.log (n : ℝ))^a := by
  let L := 1+Real.log (n : ℝ)
  have hL : 0 < L := by
    dsimp only [L]
    linarith only [Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega) : (1 : ℝ) ≤ n)]
  have hY : ∀ k ∈ bandIndices n, 2 * modulusCost (bandCap n k) * Y k ≤
      (8*C) * (n : ℝ) / L^(a+1) := by
    intro k hk
    obtain ⟨hK0,hK⟩ := band_modulusCost_bounds hn k
    calc
      _ ≤ (2 * modulusCost (bandCap n k)) * (C * (n : ℝ) / L^(a+3)) :=
        mul_le_mul_of_nonneg_left (hBand k hk) (by positivity)
      _ ≤ (8*L^2) * (C * (n : ℝ) / L^(a+3)) := by
        apply mul_le_mul_of_nonneg_right _ (div_nonneg (mul_nonneg hC (Nat.cast_nonneg _)) (pow_nonneg hL.le _))
        exact (mul_le_mul_of_nonneg_left hK (by norm_num)).trans_eq (by ring)
      _ = _ := by
        rw [show a+3 = (a+1)+2 by omega, pow_add]
        field_simp [hL.ne'] <;> ring
  exact (sum_band_residual_le n a (by omega) (8*C) (by positivity) _ hY).trans_eq (by ring)

set_option maxHeartbeats 2500000 in
theorem maskedEnergy_le_sum_bands (n : ℕ)
    (M : ℕ → ℕ → Set ℝ) (hMeas : ∀ q a, MeasurableSet (M q a))
    (F : ℕ → ℕ → ℝ → ℂ) (hF : ∀ q a, Continuous (F q a)) (Y : ℕ → ℝ)
    (hBound : ∀ k ∈ bandIndices n, maskedEnergy (bandModuli n k) M F ≤ Y k) :
    maskedEnergy (Icc 1 (shortCap n)) M F ≤ ∑ k ∈ bandIndices n, Y k := by
  have he := PacketFixedWindowPhysical.maskedEnergy_partition (Icc 1 (shortCap n)) (bandIndices n)
    (Nat.log 2) (fun _ hq => band_index_mem hq) M hMeas F hF
  exact he.le.trans (sum_le_sum hBound)

set_option maxHeartbeats 2500000 in
theorem maskedEnergy_le_of_bandResidual (n a : ℕ) (hn : 1 ≤ n) (C : ℝ) (hC : 0 ≤ C)
    (M : ℕ → ℕ → Set ℝ) (hMeas : ∀ q a, MeasurableSet (M q a))
    (F : ℕ → ℕ → ℝ → ℂ) (hF : ∀ q a, Continuous (F q a))
    (hBand : ∀ k ∈ bandIndices n,
      maskedEnergy (bandModuli n k) M F ≤ C * (n : ℝ) / (1+Real.log (n : ℝ))^(a+1)) :
    maskedEnergy (Icc 1 (shortCap n)) M F ≤
      bandCountConstant * C * (n : ℝ) / (1+Real.log (n : ℝ))^a :=
  (maskedEnergy_le_sum_bands n M hMeas F hF _ hBand).trans
    (sum_band_residual_le n a hn C hC _ (fun _ _ => le_rfl))

set_option maxHeartbeats 2500000 in
theorem maskedEnergy_le_of_bandPrimitive (n a : ℕ) (hn : 2 ≤ n) (C : ℝ) (hC : 0 ≤ C)
    (M : ℕ → ℕ → Set ℝ) (hMeas : ∀ q a, MeasurableSet (M q a))
    (F : ℕ → ℕ → ℝ → ℂ) (hF : ∀ q a, Continuous (F q a)) (Y : ℕ → ℝ)
    (hPhysical : ∀ k ∈ bandIndices n,
      maskedEnergy (bandModuli n k) M F ≤ 2 * modulusCost (bandCap n k) * Y k)
    (hPrimitive : ∀ k ∈ bandIndices n, Y k ≤ C * (n : ℝ) / (1+Real.log (n : ℝ))^(a+3)) :
    maskedEnergy (Icc 1 (shortCap n)) M F ≤
      8 * bandCountConstant * C * (n : ℝ) / (1+Real.log (n : ℝ))^a :=
  (maskedEnergy_le_sum_bands n M hMeas F hF _ hPhysical).trans
    (sum_band_primitive_cost_le n a hn C hC Y hPrimitive)

set_option maxHeartbeats 2500000 in
theorem residualEnergy_eq_maskedEnergy (M n : ℕ) (W : ℝ → ℂ) :
    residualEnergy M n W =
      maskedEnergy (Icc 1 (shortCap n)) (shortCell n) (fun q a => offsetResidual M n q a W) := by
  simp only [residualEnergy, maskedEnergy, closedNumerators, PacketFixedWindowPole.numerators,
    offsetResidual_translate]

set_option maxHeartbeats 2500000 in
theorem shortEnergy_le_of_bandResidual (M n a : ℕ) (hn : 1 ≤ n) (C : ℝ) (hC : 0 ≤ C)
    {V W : ℝ → ℂ} (hV : Continuous V) (hW : Continuous W)
    (hBand : ∀ k ∈ bandIndices n,
      maskedEnergy (bandModuli n k) (shortCell n) (fun q a => offsetResidual M n q a W) ≤
        C * (n : ℝ) / (1+Real.log (n : ℝ))^(a+1)) :
    shortEnergy n V ≤ 2 * prefixEnergy V W + 4 * (poleEnergy M n +
      bandCountConstant * C * (n : ℝ) / (1+Real.log (n : ℝ))^a) := by
  have hResidual : residualEnergy M n W ≤
      bandCountConstant * C * (n : ℝ) / (1+Real.log (n : ℝ))^a := by
    rw [residualEnergy_eq_maskedEnergy]
    exact maskedEnergy_le_of_bandResidual n a hn C hC (shortCell n) (shortCell_measurable n) _
      (fun q a => offsetResidual_continuous M n q a hW) hBand
  have hTail := PacketFixedWindowPole.shortEnergy_le_from_arcs M n hW
  have hPrefix := PacketFixedWindowPole.shortEnergy_le_from_prefix n hV hW
  linarith only [hResidual,hTail,hPrefix]

set_option maxHeartbeats 2500000 in
theorem shortEnergy_le_of_bandPrimitive (M n a : ℕ) (hn : 2 ≤ n)
    (C : ℝ) (hC : 0 ≤ C) {V W : ℝ → ℂ} (hV : Continuous V) (hW : Continuous W) (Y : ℕ → ℝ)
    (hPhysical : ∀ k ∈ bandIndices n,
      maskedEnergy (bandModuli n k) (shortCell n) (fun q a => offsetResidual M n q a W) ≤
        2 * modulusCost (bandCap n k) * Y k)
    (hPrimitive : ∀ k ∈ bandIndices n, Y k ≤ C * (n : ℝ) / (1+Real.log (n : ℝ))^(a+3)) :
    shortEnergy n V ≤ 2 * prefixEnergy V W + 4 * (poleEnergy M n +
      8 * bandCountConstant * C * (n : ℝ) / (1+Real.log (n : ℝ))^a) := by
  have hResidual : residualEnergy M n W ≤
      8 * bandCountConstant * C * (n : ℝ) / (1+Real.log (n : ℝ))^a := by
    rw [residualEnergy_eq_maskedEnergy]
    exact maskedEnergy_le_of_bandPrimitive n a hn C hC (shortCell n) (shortCell_measurable n) _
      (fun q a => offsetResidual_continuous M n q a hW) Y hPhysical hPrimitive
  have hTail := PacketFixedWindowPole.shortEnergy_le_from_arcs M n hW
  have hPrefix := PacketFixedWindowPole.shortEnergy_le_from_prefix n hV hW
  linarith only [hResidual,hTail,hPrefix]

set_option maxHeartbeats 2500000 in
theorem shortCell_support_in_band {n k q a : ℕ} (hn : 1 ≤ n) (hq : q ∈ bandModuli n k)
    {t : ℝ} (ht : t ∈ shortCell n q a) :
    |t - (a : ℝ)/q| ≤ windowRadius n k :=
  PacketFixedWindowPole.shortCell_support (shortRadius_le_bandWindow hn hq) ht

set_option maxHeartbeats 2500000 in
theorem eventual_absorb_one_log (C ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) / (1+Real.log (n : ℝ))^3 ≤
      ε * (n : ℝ) / (1+Real.log (n : ℝ))^2 := by
  have hLog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [(tendsto_atTop.1 hLog) (C/ε), eventually_ge_atTop (1 : ℕ)] with n hLogn hn
  let L := 1+Real.log (n : ℝ)
  have hL : 0 < L := by
    dsimp only [L]
    linarith only [Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n)]
  have hCoeff : C ≤ ε*L := by
    have h : C / ε ≤ L := hLogn.trans (by dsimp only [L]; linarith)
    exact ((div_le_iff₀ hε).mp h).trans_eq (mul_comm _ _)
  change C * (n : ℝ) / L^3 ≤ ε * (n : ℝ) / L^2
  calc
    _ ≤ (ε*L) * (n : ℝ) / L^3 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCoeff (Nat.cast_nonneg _)) (by positivity)
    _ = _ := by field_simp [hL.ne'] <;> ring

end PacketFixedWindowBands

end

end
end

section
section

open Finset MeasureTheory Filter DirichletCharacter
open scoped BigOperators Classical Interval Topology

namespace PacketFixedWindowArithmetic

open PacketFixedWindowPole
open PacketFixedWindowPhysical (arcProfile arcProfile_continuous closedNumerators maskedEnergy
  maskedEnergy_le_offsetEnergy maskedEnergy_sum_le primitive_residual_energy_le bandEnergy modulusCost)
open GoldbachGRHWindow (primeLog additiveModel_eq_moebius)
open GoldbachSmoothing (twistedCoefficient)
open GoldbachTwistedMellin (additiveWeight additiveWeight_one prime_removal sum_character_transfer)

noncomputable section

set_option maxHeartbeats 2500000 in
def primeAngleTail (M n : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Ioc M n, primeLog k * polePhase ((k : ℝ) * t)

set_option maxHeartbeats 2500000 in
def principalTail (M n r : ℕ) (β : ℝ) : ℂ :=
  if r = 1 then geometricTail M n β else 0

set_option maxHeartbeats 2500000 in
def primitivePrimeTail (M n r : ℕ) (χ : DirichletCharacter ℂ r) (β : ℝ) : ℂ :=
  (∑ k ∈ Ioc M n, (primeLog k * polePhase ((k : ℝ) * β)) * χ (k : ZMod r)) -
    principalTail M n r β

set_option maxHeartbeats 2500000 in
def primitiveMangoldtTail (M n r : ℕ) (χ : DirichletCharacter ℂ r) (β : ℝ) : ℂ :=
  (∑ k ∈ Ioc M n, twistedCoefficient χ k * polePhase ((k : ℝ) * β)) -
    principalTail M n r β


set_option maxHeartbeats 2500000 in
theorem primitiveMangoldtTail_eq_centered_sum (M n r : ℕ) (χ : DirichletCharacter ℂ r)
    (β : ℝ) :
    primitiveMangoldtTail M n r χ β =
      ∑ k ∈ Ioc M n,
        (twistedCoefficient χ k - (if r = 1 then (1 : ℂ) else 0)) * polePhase ((k : ℝ) * β) := by
  unfold primitiveMangoldtTail principalTail geometricTail
  by_cases hr : r = 1 <;> simp [hr, sub_mul, Finset.sum_sub_distrib]

set_option maxHeartbeats 2500000 in
theorem primitiveMangoldtTail_eq_principal_character_sum (M n r : ℕ) [NeZero r]
    (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive) (β : ℝ) :
    primitiveMangoldtTail M n r χ β =
      ∑ k ∈ Ioc M n,
        (twistedCoefficient χ k - (if χ = 1 then (1 : ℂ) else 0)) *
          polePhase ((k : ℝ) * β) := by
  have h : χ = 1 ↔ r = 1 := by
    rw [eq_one_iff_conductor_eq_one, (isPrimitive_def χ).mp hχ]
  rw [primitiveMangoldtTail_eq_centered_sum]
  simp only [h]


set_option maxHeartbeats 2500000 in
def primitivePrimeCorrection (M n r : ℕ) (χ : DirichletCharacter ℂ r) (β : ℝ) : ℂ :=
  primitivePrimeTail M n r χ β - primitiveMangoldtTail M n r χ β

set_option maxHeartbeats 2500000 in
def untwistedPrimeCorrection (M n q a : ℕ) (β : ℝ) : ℂ :=
  vonMangoldtTail M n (β + (a : ℝ) / q) - primeAngleTail M n (β + (a : ℝ) / q)

set_option maxHeartbeats 2500000 in
def primeCorrectionSize (n : ℕ) : ℝ := 2 * Real.sqrt n * Real.log n

set_option maxHeartbeats 2500000 in
theorem primeCorrectionSize_nonneg (n : ℕ) : 0 ≤ primeCorrectionSize n := by
  unfold primeCorrectionSize
  exact mul_nonneg (by positivity) (Real.log_natCast_nonneg n)

set_option maxHeartbeats 2500000 in
theorem primeAngleTail_continuous (M n : ℕ) : Continuous (primeAngleTail M n) := by
  unfold primeAngleTail polePhase
  fun_prop

set_option maxHeartbeats 2500000 in
theorem principalTail_continuous (M n r : ℕ) : Continuous (principalTail M n r) := by
  unfold principalTail
  split
  · unfold geometricTail polePhase
    fun_prop
  · exact continuous_const

set_option maxHeartbeats 2500000 in
theorem primitivePrimeTail_continuous (M n r : ℕ) (χ : DirichletCharacter ℂ r) :
    Continuous (primitivePrimeTail M n r χ) := by
  apply Continuous.sub _ (principalTail_continuous M n r)
  unfold polePhase
  fun_prop

set_option maxHeartbeats 2500000 in
theorem primitiveMangoldtTail_continuous (M n r : ℕ) (χ : DirichletCharacter ℂ r) :
    Continuous (primitiveMangoldtTail M n r χ) := by
  apply Continuous.sub _ (principalTail_continuous M n r)
  unfold polePhase
  fun_prop

set_option maxHeartbeats 2500000 in
theorem primitivePrimeCorrection_continuous (M n r : ℕ) (χ : DirichletCharacter ℂ r) :
    Continuous (primitivePrimeCorrection M n r χ) :=
  (primitivePrimeTail_continuous M n r χ).sub (primitiveMangoldtTail_continuous M n r χ)

set_option maxHeartbeats 2500000 in
theorem untwistedPrimeCorrection_continuous (M n q a : ℕ) :
    Continuous (untwistedPrimeCorrection M n q a) :=
  ((vonMangoldtTail_continuous M n).sub (primeAngleTail_continuous M n)).comp
    (continuous_id.add continuous_const)

set_option maxHeartbeats 2500000 in
private theorem radians_phase (β : ℝ) (k : ℕ) :
    GoldbachTwistedMellin.phase (2 * Real.pi * β) k = polePhase ((k : ℝ) * β) := by
  unfold GoldbachTwistedMellin.phase polePhase
  apply congrArg Complex.exp
  push_cast
  ring

set_option maxHeartbeats 2500000 in
private theorem polePhase_add (x y : ℝ) : polePhase (x + y) = polePhase x * polePhase y := by
  unfold polePhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 2500000 in
theorem norm_primitivePrimeCorrection_le (M n r : ℕ) (hn : 1 ≤ n)
    (χ : DirichletCharacter ℂ r) (β : ℝ) :
    ‖primitivePrimeCorrection M n r χ β‖ ≤ primeCorrectionSize n := by
  have h := prime_removal χ M n n le_rfl hn (2 * Real.pi * β)
  simp_rw [radians_phase] at h
  unfold primitivePrimeCorrection primitivePrimeTail primitiveMangoldtTail
  rw [sub_sub_sub_cancel_right]
  exact h

set_option maxHeartbeats 2500000 in
theorem norm_untwistedPrimeCorrection_le (M n q a : ℕ) (hn : 1 ≤ n) (β : ℝ) :
    ‖untwistedPrimeCorrection M n q a β‖ ≤ primeCorrectionSize n := by
  let t := β + (a : ℝ) / q
  have h := prime_removal (1 : DirichletCharacter ℂ 1) M n n le_rfl hn (2 * Real.pi * t)
  have hk (k : ℕ) : (k : ZMod 1) = 1 := Subsingleton.elim _ _
  simp_rw [radians_phase, twistedCoefficient, Pi.mul_apply, hk, map_one, mul_one, one_mul] at h
  simpa only [untwistedPrimeCorrection, vonMangoldtTail, primeAngleTail, primeCorrectionSize, norm_sub_rev, t]
    using h

set_option maxHeartbeats 2500000 in
private theorem prime_coprime_modulus {q M k : ℕ} (hq : 0 < q) (hM : q ≤ M)
    (hk : M < k) (hp : k.Prime) : k.Coprime q :=
  hp.coprime_iff_not_dvd.mpr fun hd => (not_le_of_gt (hM.trans_lt hk)) (Nat.le_of_dvd hq hd)

set_option maxHeartbeats 2500000 in
theorem primeTail_exact_bridge {M n q a : ℕ} (hq : 0 < q) (hM : q ≤ M)
    (ha : a.Coprime q) (β : ℝ) :
    primeAngleTail M n (β + (a : ℝ) / q) -
        (ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ) * geometricTail M n β =
      arcProfile q a (primitivePrimeTail M n) β := by
  classical
  letI : NeZero q := ⟨hq.ne'⟩
  let I := Ioc M n
  let w (k : ℕ) := primeLog k * polePhase ((k : ℝ) * β)
  let A : ZMod q := a
  have hu : IsUnit A := (ZMod.isUnit_iff_coprime a q).mpr ha
  have hphase (k : ℕ) : polePhase ((k : ℝ) * (β + (a : ℝ) / q)) =
      polePhase ((k : ℝ) * β) * ZMod.stdAddChar (A * (k : ZMod q)) := by
    rw [show (k : ℝ) * (β + (a : ℝ) / q) =
      (k : ℝ) * β + (k : ℝ) * a / q by ring, polePhase_add]
    congr 1
    simpa only [A, polePhase, mul_comm (a : ℝ) (k : ℝ)] using
      (GoldbachGRHWindow.stdAddChar_nat_pair (q := q) a k).symm
  have hNonunit : (∑ k ∈ I.filter (fun k : ℕ => ¬ IsUnit (k : ZMod q)),
      w k * ZMod.stdAddChar (A * (k : ZMod q))) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    obtain ⟨hkI, hkUnit⟩ := Finset.mem_filter.mp hk
    have hnp : ¬ k.Prime := fun hp =>
      hkUnit ((ZMod.isUnit_iff_coprime k q).mpr
        (prime_coprime_modulus hq hM (Finset.mem_Ioc.mp hkI).1 hp))
    simp [w, primeLog, hnp]
  have hInduced (χ : DirichletCharacter ℂ q) :
      (∑ k ∈ I, w k * χ (k : ZMod q)) =
        ∑ k ∈ I, w k * χ.primitiveCharacter (k : ZMod χ.conductor) := by
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hp : k.Prime
    · have hcop := Nat.isCoprime_iff_coprime.mpr
        (prime_coprime_modulus hq hM (Finset.mem_Ioc.mp hk).1 hp)
      have hχ := χ.primitiveCharacter_apply_of_isCoprime hcop
      simpa only [Int.cast_natCast] using congrArg (w k * ·) hχ.symm
    · simp [w, primeLog, hp]
  have hSum : primeAngleTail M n (β + (a : ℝ) / q) =
      ∑ χ : DirichletCharacter ℂ q,
        (∑ k ∈ I, w k * χ.primitiveCharacter (k : ZMod χ.conductor)) * additiveWeight A χ := by
    calc
      _ = ∑ k ∈ I, w k * ZMod.stdAddChar (A * (k : ZMod q)) := by
        unfold primeAngleTail
        simp only [hphase, w, I, mul_assoc]
      _ = _ := by
        rw [sum_character_transfer, hNonunit, add_zero]
        simp only [hInduced, mul_comm]
  have hModel :
      (∑ χ : DirichletCharacter ℂ q, principalTail M n χ.conductor β * additiveWeight A χ) =
        (ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ) * geometricTail M n β := by
    have hPrincipal (χ : DirichletCharacter ℂ q) : χ.conductor = 1 ↔ χ = 1 :=
      eq_one_iff_conductor_eq_one.symm
    simp [principalTail, hPrincipal, additiveWeight_one,
      additiveModel_eq_moebius A hu, mul_comm]
  unfold arcProfile primitivePrimeTail
  simp only [dite_eq_right hq.ne', sub_mul, Finset.sum_sub_distrib]
  change _ = (∑ χ : DirichletCharacter ℂ q,
    (∑ k ∈ I, w k * χ.primitiveCharacter (k : ZMod χ.conductor)) * additiveWeight A χ) - _
  rw [← hSum, hModel]

set_option maxHeartbeats 2500000 in
theorem arcProfile_sub (q a : ℕ)
    (F G : (r : ℕ) → DirichletCharacter ℂ r → ℝ → ℂ) (β : ℝ) :
    arcProfile q a (fun r χ β => F r χ β - G r χ β) β =
      arcProfile q a F β - arcProfile q a G β := by
  unfold arcProfile
  by_cases hq : q = 0
  · simp [hq]
  · simp [hq, sub_mul, Finset.sum_sub_distrib]

set_option maxHeartbeats 2500000 in
theorem offsetResidual_eq_primitive_add_corrections {M n q a : ℕ}
    (hq : 0 < q) (hM : q ≤ M) (ha : a.Coprime q) (β : ℝ) :
    offsetResidual M n q a (vonMangoldtTail M n) β =
      arcProfile q a (primitiveMangoldtTail M n) β +
        (untwistedPrimeCorrection M n q a β + arcProfile q a (primitivePrimeCorrection M n) β) := by
  have hP := primeTail_exact_bridge (n := n) hq hM ha β
  unfold offsetResidual untwistedPrimeCorrection primitivePrimeCorrection
  rw [arcProfile_sub, ← hP]
  abel

end

end PacketFixedWindowArithmetic

end
end

section
section

open Finset MeasureTheory Filter DirichletCharacter
open scoped BigOperators Classical Interval Topology

namespace PacketFixedWindowArithmetic

open PacketFixedWindowPole
open PacketFixedWindowPhysical (arcProfile arcProfile_continuous closedNumerators maskedEnergy
  maskedEnergy_le_offsetEnergy maskedEnergy_sum_le primitive_residual_energy_le bandEnergy
  modulusCost shiftedMask)

noncomputable section

set_option maxHeartbeats 2500000 in
private theorem intervalIntegrable_sum_fun {ι : Type*} {a b : ℝ} (s : Finset ι)
    (f : ι → ℝ → ℝ) (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  simpa only [Finset.sum_fn] using IntervalIntegrable.sum s h

set_option maxHeartbeats 2500000 in
private theorem maskedEnergy_congr_on (Q : Finset ℕ) (S : ℕ → ℕ → Set ℝ)
    {F G : ℕ → ℕ → ℝ → ℂ}
    (h : ∀ q ∈ Q, ∀ a ∈ closedNumerators q, ∀ β, F q a β = G q a β) :
    maskedEnergy Q S F = maskedEnergy Q S G := by
  unfold maskedEnergy
  apply intervalIntegral.integral_congr
  intro t _
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro a ha
  simp_rw [h q hq a ha]

set_option maxHeartbeats 2500000 in
private theorem maskedEnergy_add_le (Q : Finset ℕ) (S : ℕ → ℕ → Set ℝ)
    (hS : ∀ q a, MeasurableSet (S q a)) (F G : ℕ → ℕ → ℝ → ℂ)
    (hF : ∀ q a, Continuous (F q a)) (hG : ∀ q a, Continuous (G q a)) :
    maskedEnergy Q S (fun q a β => F q a β + G q a β) ≤
      2 * (maskedEnergy Q S F + maskedEnergy Q S G) := by
  let modes : Finset ℕ := {0, 1}
  let H (i : ℕ) (q a : ℕ) := if i = 0 then F q a else G q a
  have hH (i q a : ℕ) : Continuous (H i q a) := by
    unfold H
    split
    · exact hF q a
    · exact hG q a
  simpa [modes, H] using maskedEnergy_sum_le modes Q S hS H hH

set_option maxHeartbeats 2500000 in
private theorem finset_denominator_count_le (P : ℕ) (Q : Finset ℕ) (hQ : Q ⊆ Icc 1 P) :
    (Q.card : ℝ) ≤ (P : ℝ) := by
  exact_mod_cast (Finset.card_le_card hQ).trans_eq (by simp [Nat.card_Icc])

set_option maxHeartbeats 2500000 in
private theorem finset_numerator_count_le (P q : ℕ) (hq : q ∈ Icc 1 P) :
    ((closedNumerators q).card : ℝ) ≤ 2 * (P : ℝ) := by
  have hCard : (closedNumerators q).card ≤ q + 1 := by
    simpa only [closedNumerators, Finset.card_range] using
      (Finset.card_le_card (Finset.filter_subset (fun a : ℕ => a.Coprime q) (range (q + 1))))
  have hRange := Finset.mem_Icc.mp hq
  exact_mod_cast (show (closedNumerators q).card ≤ 2 * P by omega)

set_option maxHeartbeats 2500000 in
private theorem maskedEnergy_le_uniform (P : ℕ) (Q : Finset ℕ) (hQ : Q ⊆ Icc 1 P)
    (S : ℕ → ℕ → Set ℝ) (W B : ℝ) (hW : 0 ≤ W)
    (hS : ∀ q a, MeasurableSet (S q a))
    (hSupp : ∀ q ∈ Q, ∀ a ∈ closedNumerators q, ∀ t ∈ S q a, |t - (a : ℝ)/q| ≤ W)
    (F : ℕ → ℕ → ℝ → ℂ) (hF : ∀ q a, Continuous (F q a))
    (hNorm : ∀ q ∈ Q, ∀ a ∈ closedNumerators q, ∀ β, ‖F q a β‖ ≤ B) :
    maskedEnergy Q S F ≤ 4 * W * (P : ℝ)^2 * B^2 := by
  let f (q a : ℕ) := (shiftedMask S q a).indicator (fun β => ‖F q a β‖^2)
  have hIntegrable (q a : ℕ) : IntervalIntegrable (f q a) volume (-W) W := by
    have hs : MeasurableSet (shiftedMask S q a) := (hS q a).preimage
      (measurable_id.add measurable_const)
    have h := ((hF q a).norm.pow 2).intervalIntegrable (μ := volume) (-W) W
    exact ⟨h.1.indicator hs, h.2.indicator hs⟩
  have hBound (q : ℕ) (hq : q ∈ Q) (a : ℕ) (ha : a ∈ closedNumerators q) (β : ℝ) :
      f q a β ≤ B^2 := by
    by_cases hβ : β ∈ shiftedMask S q a
    · exact (Set.indicator_of_mem hβ _).le.trans
        (pow_le_pow_left₀ (norm_nonneg _) (hNorm q hq a ha β) 2)
    · exact (Set.indicator_of_notMem hβ _).le.trans (sq_nonneg _)
  have hPoint (β : ℝ) : (∑ q ∈ Q, ∑ a ∈ closedNumerators q, f q a β) ≤
      2 * (P : ℝ)^2 * B^2 := by
    calc
      _ ≤ ∑ q ∈ Q, ∑ _a ∈ closedNumerators q, B^2 :=
        Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun a ha => hBound q hq a ha β
      _ ≤ ∑ _q ∈ Q, 2 * (P : ℝ) * B^2 := by
        apply Finset.sum_le_sum
        intro q hq
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (finset_numerator_count_le P q (hQ hq)) (sq_nonneg _)
      _ = (Q.card : ℝ) * (2 * (P : ℝ) * B^2) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (P : ℝ) * (2 * (P : ℝ) * B^2) :=
        mul_le_mul_of_nonneg_right (finset_denominator_count_le P Q hQ) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∫ β in (-W)..W, ∑ q ∈ Q, ∑ a ∈ closedNumerators q, f q a β :=
      maskedEnergy_le_offsetEnergy Q S W hW hS hSupp F hF
    _ ≤ ∫ _β in (-W)..W, 2 * (P : ℝ)^2 * B^2 := by
      apply intervalIntegral.integral_mono_on (neg_le_self hW)
      · exact intervalIntegrable_sum_fun Q _ (fun q _ =>
          intervalIntegrable_sum_fun (closedNumerators q) _ (fun a _ => hIntegrable q a))
      · exact continuous_const.intervalIntegrable ..
      · exact fun β _ => hPoint β
    _ = _ := by
      rw [intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      ring

set_option maxHeartbeats 2500000 in
private theorem bandEnergy_le_uniform (W B : ℝ) (hW : 0 ≤ W)
    (f : ℝ → ℂ) (hf : Continuous f) (hNorm : ∀ β, ‖f β‖ ≤ B) :
    bandEnergy f W ≤ 2 * W * B^2 := by
  unfold bandEnergy
  calc
    _ ≤ ∫ _β in (-W)..W, B^2 :=
      intervalIntegral.integral_mono_on (neg_le_self hW) ((hf.norm.pow 2).intervalIntegrable ..)
        (continuous_const.intervalIntegrable ..)
        (fun β _ => pow_le_pow_left₀ (norm_nonneg _) (hNorm β) 2)
    _ = _ := by
      rw [intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      ring

set_option maxHeartbeats 2500000 in
private theorem primitive_prime_correction_sum_le (M n P : ℕ) (hn : 1 ≤ n)
    (W : ℝ) (hW : 0 ≤ W) :
    (∑ r ∈ Icc 1 P, ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter
        (fun ψ => ψ.IsPrimitive), bandEnergy (primitivePrimeCorrection M n r ψ) W) ≤
      (P : ℝ)^2 * (2 * W * (primeCorrectionSize n)^2) := by
  let C := 2 * W * (primeCorrectionSize n)^2
  have hC : 0 ≤ C := by positivity
  calc
    _ ≤ ∑ r ∈ Icc 1 P, ∑ _ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter
        (fun ψ => ψ.IsPrimitive), C := by
      apply Finset.sum_le_sum
      intro r hr
      exact Finset.sum_le_sum fun ψ _ =>
        bandEnergy_le_uniform W (primeCorrectionSize n) hW _
          (primitivePrimeCorrection_continuous M n r ψ) (norm_primitivePrimeCorrection_le M n r hn ψ)
    _ ≤ ∑ _r ∈ Icc 1 P, (P : ℝ) * C := by
      apply Finset.sum_le_sum
      intro r hr
      letI : NeZero r := ⟨(show 0 < r from (Finset.mem_Icc.mp hr).1).ne'⟩
      have hCard : Fintype.card (DirichletCharacter ℂ r) = r.totient := by
        rw [← Nat.card_eq_fintype_card]
        exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ r
      have hc : (((univ : Finset (DirichletCharacter ℂ r)).filter
          (fun ψ => ψ.IsPrimitive)).card : ℝ) ≤ (P : ℝ) := by
        have hψ := Finset.card_filter_le (s := (univ : Finset (DirichletCharacter ℂ r)))
          (p := fun ψ => ψ.IsPrimitive)
        rw [Finset.card_univ, hCard] at hψ
        exact_mod_cast hψ.trans ((Nat.totient_le r).trans (Finset.mem_Icc.mp hr).2)
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc hC
    _ = _ := by simp [Nat.card_Icc, nsmul_eq_mul, C, pow_two, mul_assoc]

set_option maxHeartbeats 2500000 in
private theorem modulusCost_nonneg (P : ℕ) : 0 ≤ modulusCost P := by
  have h₁ := Real.log_natCast_nonneg (P+2)
  have h₂ := Real.log_natCast_nonneg P
  unfold modulusCost
  positivity

-- The two prime-power corrections use the squared numerator sum before the modulus sum.
set_option maxHeartbeats 800000 in
theorem arithmetic_corrections_masked_energy_le (M n P : ℕ) (hn : 1 ≤ n)
    (Q : Finset ℕ) (hQ : Q ⊆ Icc 1 P)
    (S : ℕ → ℕ → Set ℝ) (W : ℝ) (hW : 0 ≤ W) (hS : ∀ q a, MeasurableSet (S q a))
    (hSupp : ∀ q ∈ Q, ∀ a ∈ closedNumerators q, ∀ t ∈ S q a, |t - (a : ℝ)/q| ≤ W) :
    maskedEnergy Q S (fun q a β => untwistedPrimeCorrection M n q a β +
      arcProfile q a (primitivePrimeCorrection M n) β) ≤
      8 * (1 + modulusCost P) * W * (P : ℝ)^2 * (primeCorrectionSize n)^2 := by
  let D := untwistedPrimeCorrection M n
  let F (q a : ℕ) := arcProfile q a (primitivePrimeCorrection M n)
  have hD := maskedEnergy_le_uniform P Q hQ S W (primeCorrectionSize n) hW
    hS hSupp D (untwistedPrimeCorrection_continuous M n)
      (fun q _ a _ => norm_untwistedPrimeCorrection_le M n q a hn)
  have hF_cont := primitivePrimeCorrection_continuous M n
  have hF := (primitive_residual_energy_le P Q hQ S W hW hS hSupp _ hF_cont).trans
    (mul_le_mul_of_nonneg_left (primitive_prime_correction_sum_le M n P hn W hW)
      (mul_nonneg (by norm_num) (modulusCost_nonneg P)))
  calc
    _ ≤ 2 * (maskedEnergy Q S D + maskedEnergy Q S F) :=
      maskedEnergy_add_le Q S hS D F (untwistedPrimeCorrection_continuous M n)
        (fun q a => arcProfile_continuous q a _ hF_cont)
    _ ≤ 2 * (4 * W * (P : ℝ)^2 * (primeCorrectionSize n)^2 +
        2 * modulusCost P * ((P : ℝ)^2 * (2 * W * (primeCorrectionSize n)^2))) :=
      mul_le_mul_of_nonneg_left (add_le_add hD hF) (by norm_num)
    _ = _ := by ring

set_option maxHeartbeats 800000 in
theorem tail_residual_energy_le_primitive_and_prime_powers (M n P : ℕ) (hn : 1 ≤ n)
    (hM : P ≤ M) (Q : Finset ℕ) (hQ : Q ⊆ Icc 1 P)
    (S : ℕ → ℕ → Set ℝ) (W : ℝ) (hW : 0 ≤ W) (hS : ∀ q a, MeasurableSet (S q a))
    (hSupp : ∀ q ∈ Q, ∀ a ∈ closedNumerators q, ∀ t ∈ S q a, |t - (a : ℝ)/q| ≤ W) :
    maskedEnergy Q S (fun q a => offsetResidual M n q a (vonMangoldtTail M n)) ≤
      2 * (maskedEnergy Q S (fun q a => arcProfile q a (primitiveMangoldtTail M n)) +
        8 * (1 + modulusCost P) * W * (P : ℝ)^2 * (primeCorrectionSize n)^2) := by
  let F (q a : ℕ) := arcProfile q a (primitiveMangoldtTail M n)
  let G (q a : ℕ) (β : ℝ) := untwistedPrimeCorrection M n q a β +
    arcProfile q a (primitivePrimeCorrection M n) β
  have hF_cont (q a : ℕ) : Continuous (F q a) :=
    arcProfile_continuous q a _ (primitiveMangoldtTail_continuous M n)
  have hG_cont (q a : ℕ) : Continuous (G q a) :=
    (untwistedPrimeCorrection_continuous M n q a).add
      (arcProfile_continuous q a _ (primitivePrimeCorrection_continuous M n))
  calc
    _ = maskedEnergy Q S (fun q a β => F q a β + G q a β) := by
      apply maskedEnergy_congr_on
      intro q hq a ha β
      obtain ⟨hq₀, hqP⟩ := Finset.mem_Icc.mp (hQ hq)
      have hc := (Finset.mem_filter.mp ha).2
      exact offsetResidual_eq_primitive_add_corrections hq₀ (hqP.trans hM) hc β
    _ ≤ 2 * (maskedEnergy Q S F + maskedEnergy Q S G) :=
      maskedEnergy_add_le Q S hS F G hF_cont hG_cont
    _ ≤ _ := by
      have hCorrection : maskedEnergy Q S G ≤
          8 * (1 + modulusCost P) * W * (P : ℝ)^2 * (primeCorrectionSize n)^2 :=
        arithmetic_corrections_masked_energy_le M n P hn Q hQ S W hW hS hSupp
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hCorrection) (by norm_num)

end

end PacketFixedWindowArithmetic

end
end

section
section

open Finset MeasureTheory Filter DirichletCharacter
open scoped BigOperators Interval Topology

namespace PacketFixedWindowArithmetic

open PacketFixedWindowPole
open PacketFixedWindowBands
open PacketFixedWindowPhysical (arcProfile closedNumerators maskedEnergy modulusCost)

noncomputable section

set_option maxHeartbeats 2500000 in
theorem shortCap_le_prefixCut {n : ℕ} (hn : 1 ≤ n) : shortCap n ≤ prefixCut n := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h := (shortCap_le_power n).trans
    (Real.rpow_le_rpow_of_exponent_le hnR (show (3/10 : ℝ) ≤ 99/100 by norm_num))
  exact_mod_cast h.trans (rpow_le_prefixCut n)

set_option maxHeartbeats 2500000 in
def bandPrimePowerBudget (n k : ℕ) : ℝ :=
  8 * (1 + modulusCost (bandCap n k)) * windowRadius n k * (bandCap n k : ℝ)^2 *
    (primeCorrectionSize n)^2

set_option maxHeartbeats 2500000 in
theorem band_tail_residual_energy_le_primitive (n k : ℕ) (hn : 1 ≤ n) :
    maskedEnergy (bandModuli n k) (shortCell n)
      (fun q a => offsetResidual (prefixCut n) n q a (vonMangoldtTail (prefixCut n) n)) ≤
      2 * (maskedEnergy (bandModuli n k) (shortCell n)
        (fun q a => arcProfile q a (primitiveMangoldtTail (prefixCut n) n)) +
        bandPrimePowerBudget n k) := by
  have hP : bandCap n k ≤ prefixCut n :=
    (bandCap_le_shortCap n k).trans (shortCap_le_prefixCut hn)
  exact tail_residual_energy_le_primitive_and_prime_powers
    (prefixCut n) n (bandCap n k) hn hP (bandModuli n k) (bandModuli_subset_cap n k)
    (shortCell n) (windowRadius n k) (windowRadius_nonneg n k) (shortCell_measurable n)
    (fun _ hq _ _ _ ht => shortCell_support_in_band hn hq ht)

set_option maxHeartbeats 2500000 in
theorem bandPrimePowerBudget_le (n k : ℕ) (hn : 2 ≤ n) :
    bandPrimePowerBudget n k ≤ 32 * (n : ℝ)^(4/5 : ℝ) * (1+Real.log (n : ℝ))^4 := by
  let x : ℝ := n
  let L := 1 + Real.log x
  have hn₁ : 1 ≤ n := by omega
  have hx : 1 ≤ x := by dsimp only [x]; exact_mod_cast hn₁
  have hx₀ := zero_lt_one.trans_le hx
  have hLog₀ : 0 ≤ Real.log x := Real.log_nonneg hx
  have hL₁ : 1 ≤ L := by dsimp only [L]; linarith only [hLog₀]
  have hL₀ : 0 ≤ L := zero_le_one.trans hL₁
  obtain ⟨hCost₀, hCost⟩ := band_modulusCost_bounds hn k
  change modulusCost (bandCap n k) ≤ 4*L^2 at hCost
  have hCost' : 1 + modulusCost (bandCap n k) ≤ 5*L^2 := by
    linarith only [hCost, (one_le_pow₀ hL₁ : 1 ≤ L^2)]
  have hPrimeSq : (primeCorrectionSize n)^2 ≤ 4*x*L^2 := by
    calc
      _ = 4*x*(Real.log x)^2 := by
        unfold primeCorrectionSize
        change (2 * Real.sqrt x * Real.log x)^2 = _
        rw [mul_pow, mul_pow, Real.sq_sqrt hx₀.le]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hLog₀ (show Real.log x ≤ L by dsimp only [L]; linarith) 2) (by positivity)
  have hWQ := windowRadius_mul_bandCap_sq_le hn₁ k
  have hWQ₀ : 0 ≤ windowRadius n k * (bandCap n k : ℝ)^2 :=
    mul_nonneg (windowRadius_nonneg n k) (sq_nonneg _)
  have hXPower : 0 < x^(1/5 : ℝ) := Real.rpow_pos_of_pos hx₀ _
  have hQuot : x / x^(1/5 : ℝ) = x^(4/5 : ℝ) := calc
    _ = x^(1 : ℝ)/x^(1/5 : ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_sub hx₀]; norm_num
  calc
    _ = (8*(1 + modulusCost (bandCap n k))) *
        (windowRadius n k*(bandCap n k : ℝ)^2) * (primeCorrectionSize n)^2 := by
      unfold bandPrimePowerBudget
      ring
    _ ≤ (8*(5*L^2)) * (1/(6*x^(1/5 : ℝ))) * (4*x*L^2) :=
      mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left hCost' (by norm_num)) hWQ hWQ₀ (by positivity))
        hPrimeSq (sq_nonneg _) (by positivity)
    _ = (80/3 : ℝ) * (x/x^(1/5 : ℝ)) * L^4 := by
      field_simp [hXPower.ne'] <;> ring
    _ = (80/3 : ℝ) * x^(4/5 : ℝ) * L^4 := by rw [hQuot]
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hx₀.le _)) (by positivity)

set_option maxHeartbeats 2500000 in
theorem eventually_bandPrimePowerBudget_le (a : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
      bandPrimePowerBudget n k ≤ 32*(n : ℝ)/(1+Real.log (n : ℝ))^a := by
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hPower := hNat.eventually
    (PacketFixedWindowMoment.eventually_power_saving (a+4) (by norm_num : (0 : ℝ) < 1/5))
  filter_upwards [eventually_ge_atTop (2 : ℕ), hPower] with n hn hPower
  intro k
  let x : ℝ := n
  let L := 1 + Real.log x
  have hx : 1 ≤ x := by dsimp only [x]; exact_mod_cast (show 1 ≤ n by omega)
  have hx₀ := zero_lt_one.trans_le hx
  have hL : 0 < L := by dsimp only [L]; linarith only [Real.log_nonneg hx]
  change x^(-(1/5 : ℝ)) ≤ 1/L^(a+4) at hPower
  have hPow : x*x^(-(1/5 : ℝ)) = x^(4/5 : ℝ) := calc
    _ = x^(1 : ℝ)*x^(-(1/5 : ℝ)) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hx₀]; norm_num
  calc
    _ ≤ 32*x^(4/5 : ℝ)*L^4 := bandPrimePowerBudget_le n k hn
    _ = (32*x)*(x^(-(1/5 : ℝ))*L^4) := by
      rw [show (32*x)*(x^(-(1/5 : ℝ))*L^4) = 32*(x*x^(-(1/5 : ℝ)))*L^4 by ring, hPow]
    _ ≤ (32*x)*((1/L^(a+4))*L^4) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPower (by positivity)) (by positivity)
    _ = _ := by
      change (32*x)*((1/L^(a+4))*L^4) = 32*x/L^a
      rw [pow_add]
      field_simp [hL.ne'] <;> ring

end

end PacketFixedWindowArithmetic

end
end

section
open Finset MeasureTheory
open scoped BigOperators ComplexConjugate Interval

/- Finite Fourier and window transfer from Conjectures.Goldbach.LowSkirtFromShortProgressions.
   Source commit 9307efdd28b54073bdac386f3bf9d9c7c091bda4. -/
namespace GoldbachWindow

set_option maxHeartbeats 2500000 in
private noncomputable def phase (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

set_option maxHeartbeats 2500000 in
private theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/- The finite Fourier series with coefficient list indexed by `range N`. -/
set_option maxHeartbeats 2500000 in
noncomputable def poly (N : ℕ) (b : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ j ∈ range N, b j * phase ((j : ℝ) * t)

set_option maxHeartbeats 2500000 in
private theorem phase_cont : Continuous phase := by unfold phase; fun_prop

set_option maxHeartbeats 2500000 in
private theorem poly_cont (N : ℕ) (b : ℕ → ℂ) : Continuous (poly N b) := by
  unfold poly
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (phase_cont.comp (by fun_prop))

set_option maxHeartbeats 2500000 in
private theorem phase_int (m : ℤ) : phase (m : ℝ) = 1 := by
  unfold phase
  have h : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) =
      (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

-- The mode integral uses the same orthogonality as Clrs17, Goldbach PR 158.
set_option maxHeartbeats 2500000 in
private theorem mode_integral (m : ℤ) :
    (∫ t in (0 : ℝ)..1, phase ((m : ℝ) * t)) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst m
    simp [phase]
  let c : ℂ := (m : ℂ) * (2 * Real.pi * Complex.I)
  have he (t : ℝ) : phase ((m : ℝ) * t) = Complex.exp (c * (t : ℂ)) := by
    unfold phase c
    congr 1
    push_cast
    ring
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (by exact_mod_cast hm)
      (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
        Complex.I_ne_zero)
  simp_rw [he]
  rw [integral_exp_mul_complex hc]
  simp [hm, c, Complex.exp_int_mul_two_pi_mul_I]

set_option maxHeartbeats 2500000 in
private theorem phase_conj (t : ℝ) : conj (phase t) = phase (-t) := by
  unfold phase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

set_option maxHeartbeats 2500000 in
theorem parseval (N : ℕ) (b : ℕ → ℂ) :
    (∫ t in (0 : ℝ)..1, ‖poly N b t‖^2) = ∑ k ∈ range N, ‖b k‖^2 := by
  let term (k j : ℕ) (t : ℝ) :=
    (conj (b k) * b j) * phase ((((j : ℤ) - (k : ℤ)) : ℝ) * t)
  let cross (t : ℝ) := ∑ k ∈ range N, ∑ j ∈ range N, term k j t
  have hc (k j : ℕ) : Continuous (term k j) := by
    unfold term phase
    fun_prop
  have hcross : Continuous cross := continuous_finsetSum _ fun k _ =>
    continuous_finsetSum _ fun j _ => hc k j
  have hexpand (t : ℝ) : ((‖poly N b t‖^2 : ℝ) : ℂ) = cross t := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    simp only [poly, cross, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp [term]
    simp only [map_mul, phase_conj]
    simp only [Int.cast_natCast]
    rw [show ((j : ℝ) - (k : ℝ)) * t =
      -((k : ℝ) * t) + (j : ℝ) * t by ring, phase_add]
    ring
  have hint : (∫ t in (0 : ℝ)..1, cross t) = (↑(∑ k ∈ range N, ‖b k‖^2) : ℂ) := by
    dsimp only [cross]
    rw [intervalIntegral.integral_finsetSum
      (fun k _ => (continuous_finsetSum _ fun j _ => hc k j).intervalIntegrable _ _),
      Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [intervalIntegral.integral_finsetSum fun j _ => (hc k j).intervalIntegrable _ _]
    have hmode (j : ℕ) : (∫ t in (0 : ℝ)..1, term k j t) =
        (conj (b k) * b j) * (if j = k then 1 else 0) := by
      have hm : (∫ t in (0 : ℝ)..1, phase (((j : ℝ) - (k : ℝ)) * t)) =
          if j = k then 1 else 0 := by
        simpa only [Int.cast_sub, Int.cast_natCast, sub_eq_zero, Int.ofNat_inj]
          using mode_integral ((j : ℤ) - (k : ℤ))
      unfold term
      rw [intervalIntegral.integral_const_mul]
      exact congrArg ((conj (b k) * b j) * ·) hm
    simp only [hmode]
    rw [Finset.sum_eq_single_of_mem k hk]
    · simp [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    · intro j _ hne
      simp [hne]
  have hre :
      (∫ t in (0 : ℝ)..1, (cross t).re) = (∫ t in (0 : ℝ)..1, cross t).re := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact integral_re (hcross.intervalIntegrable (0 : ℝ) 1).1
  calc
    _ = ∫ t in (0 : ℝ)..1, (cross t).re := by
      apply intervalIntegral.integral_congr
      intro t _
      simpa only [Complex.ofReal_re] using congrArg Complex.re (hexpand t)
    _ = _ := by rw [hre, hint, Complex.ofReal_re]

/- The coefficient at frequency `m` after multiplying by the length-`h` box. -/
set_option maxHeartbeats 2500000 in
noncomputable def moving (N h : ℕ) (b : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∑ x ∈ ((range N) ×ˢ (range h)).filter (fun x => x.1 + x.2 = m), b x.1

set_option maxHeartbeats 2500000 in
theorem moving_eq_sum (N h : ℕ) (b : ℕ → ℂ) (m : ℕ) :
    moving N h b m = ∑ k ∈ (range N).filter (fun k => m + 1 - h ≤ k ∧ k ≤ m), b k := by
  classical
  unfold moving
  refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    obtain ⟨⟨hk, hj⟩, heq⟩ := (Finset.mem_filter.mp hx).imp (fun hp => Finset.mem_product.mp hp) id
    have hj' := mem_range.mp hj
    exact Finset.mem_filter.mpr ⟨hk, by omega, by omega⟩
  · intro x hx y hy hxy
    have heqx := (Finset.mem_filter.mp hx).2
    have heqy := (Finset.mem_filter.mp hy).2
    exact Prod.ext hxy (by omega)
  · intro k hk
    obtain ⟨hk', hlo, hhi⟩ := Finset.mem_filter.mp hk
    refine ⟨(k, m - k), ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hk', mem_range.mpr (by omega)⟩, by omega⟩

set_option maxHeartbeats 2500000 in
theorem poly_moving_mul (N h : ℕ) (b : ℕ → ℂ) (t : ℝ) :
    poly (N + h) (moving N h b) t = poly N b t * poly h (fun _ => 1) t := by
  unfold poly
  have hmaps (x : ℕ × ℕ) (hx : x ∈ (range N) ×ˢ (range h)) :
      x.1 + x.2 ∈ range (N + h) := by
    obtain ⟨hk, hj⟩ := Finset.mem_product.mp hx
    simp only [Finset.mem_range] at hk hj
    exact mem_range.mpr (by omega)
  calc
    _ = ∑ m ∈ range (N + h), ∑ x ∈ ((range N) ×ˢ (range h)).filter
        (fun x => x.1 + x.2 = m), b x.1 * phase ((x.1 : ℝ) * t + (x.2 : ℝ) * t) := by
      apply Finset.sum_congr rfl
      intro m _
      rw [moving, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x hx
      have hsum := (Finset.mem_filter.mp hx).2
      have hsumR : (x.1 : ℝ) + x.2 = m := by exact_mod_cast hsum
      rw [← add_mul, hsumR]
    _ = ∑ x ∈ (range N) ×ˢ (range h), b x.1 * phase ((x.1 : ℝ) * t + (x.2 : ℝ) * t) :=
      Finset.sum_fiberwise_of_maps_to hmaps _
    _ = _ := by
      rw [Finset.sum_product, Finset.sum_mul_sum]
      simp only [one_mul, phase_add, mul_assoc]

set_option maxHeartbeats 2500000 in
private theorem box_lower {h : ℕ} {t : ℝ} (ht : 6 * (h : ℝ) * |t| ≤ 1) :
    (h : ℝ) / 2 ≤ ‖poly h (fun _ => 1) t‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  unfold poly
  simp only [one_mul, Complex.re_sum, phase, Complex.exp_ofReal_mul_I_re]
  calc
    _ = ∑ _ ∈ range h, (1 / 2 : ℝ) := by rw [Finset.sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      have hjh : (j : ℝ) ≤ h := by exact_mod_cast (mem_range.mp hj).le
      have hfac := mul_le_mul_of_nonneg_right hjh (abs_nonneg t)
      have hangle : |2 * Real.pi * ((j : ℝ) * t)| ≤ Real.pi / 3 := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi), abs_mul,
          abs_of_nonneg (Nat.cast_nonneg j : 0 ≤ (j : ℝ))]
        calc
          _ ≤ (2 * Real.pi) * ((h : ℝ) * |t|) := mul_le_mul_of_nonneg_left hfac (by positivity)
          _ ≤ _ := by
            have h' : (h : ℝ) * |t| ≤ 1 / 6 := by linarith only [ht]
            have h'' := mul_le_mul_of_nonneg_left h' (show 0 ≤ 2 * Real.pi by positivity)
            linarith only [h'']
      rw [← Real.cos_pi_div_three, ← Real.cos_abs (2 * Real.pi * ((j : ℝ) * t))]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hangle

set_option maxHeartbeats 600000 in
/- A finite version of the low-frequency window estimate, using exact Parseval on one period. -/
set_option maxHeartbeats 2500000 in
theorem low_frequency_le (N h : ℕ) (b : ℕ → ℂ) (δ : ℝ)
    (hpos : 0 < h) (hδ : 0 ≤ δ) (hwidth : 6 * (h : ℝ) * δ ≤ 1) :
    (h : ℝ)^2 / 4 * (∫ t in (-δ)..δ, ‖poly N b t‖^2) ≤
      ∑ m ∈ range (N + h), ‖moving N h b m‖^2 := by
  have hδsmall : δ ≤ 1 / 2 := by
    have hh : (1 : ℝ) ≤ h := by exact_mod_cast hpos
    have hmul := mul_le_mul_of_nonneg_right hh hδ
    nlinarith only [hmul, hwidth]
  have hre : -δ ≤ δ := by linarith
  have hline (t : ℝ) (ht : t ∈ Set.Icc (-δ) δ) :
      (h : ℝ)^2 / 4 * ‖poly N b t‖^2 ≤ ‖poly (N + h) (moving N h b) t‖^2 := by
    have ht' : |t| ≤ δ := abs_le.mpr ht
    have hb := box_lower ((mul_le_mul_of_nonneg_left ht'
      (by positivity : 0 ≤ 6 * (h : ℝ))).trans hwidth)
    rw [poly_moving_mul, norm_mul, mul_pow]
    have hb' := pow_le_pow_left₀ (by positivity : 0 ≤ (h : ℝ) / 2) hb 2
    rw [show (h : ℝ)^2 / 4 = ((h : ℝ) / 2)^2 by ring, mul_comm]
    exact mul_le_mul_of_nonneg_left hb' (by positivity)
  let F (t : ℝ) := ‖poly (N + h) (moving N h b) t‖^2
  have hF : Continuous F := (poly_cont _ _).norm.pow 2
  have hpolyper : Function.Periodic (poly (N + h) (moving N h b)) 1 := by
    intro t
    unfold poly
    apply Finset.sum_congr rfl
    intro m _
    have hm : phase (m : ℝ) = 1 := by
      simpa only [Int.cast_natCast] using phase_int (m : ℤ)
    rw [mul_add, phase_add, mul_one, hm, mul_one]
  have hper : Function.Periodic F 1 := by
    intro t
    dsimp only [F]
    rw [hpolyper t]
  calc
    _ = ∫ t in (-δ)..δ, (h : ℝ)^2 / 4 * ‖poly N b t‖^2 :=
      (intervalIntegral.integral_const_mul _ (fun t : ℝ => ‖poly N b t‖^2)).symm
    _ ≤ ∫ t in (-δ)..δ, F t :=
      intervalIntegral.integral_mono_on hre
        ((continuous_const.mul ((poly_cont _ _).norm.pow 2)).intervalIntegrable _ _)
        (hF.intervalIntegrable _ _) hline
    _ ≤ ∫ t in (-(1/2):ℝ)..(-(1/2)+1), F t :=
      intervalIntegral.integral_mono_interval (by linarith) hre (by linarith)
        (Filter.Eventually.of_forall (fun _ => by dsimp [F]; positivity)) (hF.intervalIntegrable _ _)
    _ = ∫ t in (0 : ℝ)..1, F t := by
      simpa only [zero_add] using hper.intervalIntegral_add_eq (-(1/2)) 0
    _ = _ := parseval _ _

end GoldbachWindow

noncomputable section
namespace PacketClippedFixedWindow

/- Restriction of an integer coefficient sequence to the interval (M, n]. -/
set_option maxHeartbeats 2500000 in
def clippedPrefix (M n : ℕ) (b : ℕ → ℂ) (k : ℕ) : ℂ :=
  if M < k ∧ k ≤ n then b k else 0

/- The moving interval with upper endpoint m, clipped at both ends of (M, n]. -/
set_option maxHeartbeats 2500000 in
def clippedWindow (M n h m : ℕ) : Finset ℕ :=
  (Icc (m + 1 - h) m).filter (fun k => M < k ∧ k ≤ n)

set_option maxHeartbeats 2500000 in
theorem moving_clipped_eq_sum (M n h m : ℕ) (b : ℕ → ℂ) :
    GoldbachWindow.moving (n + 1) h (clippedPrefix M n b) m =
      ∑ k ∈ clippedWindow M n h m, b k := by
  rw [GoldbachWindow.moving_eq_sum]
  unfold clippedPrefix
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext k
  simp only [clippedWindow, mem_filter, mem_range, mem_Icc]
  omega

set_option maxHeartbeats 2500000 in
theorem moving_clipped_of_interior {M n h y : ℕ} (hy : M ≤ y)
    (hyh : y + h ≤ n) (b : ℕ → ℂ) :
    GoldbachWindow.moving (n + 1) h (clippedPrefix M n b) (y + h) =
      ∑ k ∈ Ioc y (y + h), b k := by
  rw [moving_clipped_eq_sum]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext k
  simp only [clippedWindow, mem_filter, mem_Icc, mem_Ioc]
  omega

set_option maxHeartbeats 2500000 in
theorem moving_clipped_eq_zero {M n h m : ℕ} (hm : m ≤ M ∨ n + h ≤ m)
    (b : ℕ → ℂ) :
    GoldbachWindow.moving (n + 1) h (clippedPrefix M n b) m = 0 := by
  rw [moving_clipped_eq_sum]
  apply Finset.sum_eq_zero
  intro k hk
  simp only [clippedWindow, mem_filter, mem_Icc] at hk
  omega

set_option maxHeartbeats 2500000 in
private theorem clippedWindow_card_le (M n h m : ℕ) :
    (clippedWindow M n h m).card ≤ h := by
  calc
    _ ≤ (Icc (m + 1 - h) m).card := Finset.card_filter_le _ _
    _ = m + 1 - (m + 1 - h)  := Nat.card_Icc _ _
    _ ≤ h := by omega

set_option maxHeartbeats 2500000 in
theorem norm_moving_clipped_le {M n h : ℕ} (b : ℕ → ℂ) (B : ℝ)
    (hB : 0 ≤ B) (hb : ∀ k ∈ Ioc M n, ‖b k‖ ≤ B) (m : ℕ) :
    ‖GoldbachWindow.moving (n + 1) h (clippedPrefix M n b) m‖ ≤ (h : ℝ) * B := by
  rw [moving_clipped_eq_sum]
  calc
    _ ≤ ∑ k ∈ clippedWindow M n h m, ‖b k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ clippedWindow M n h m, B := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' := (mem_filter.mp hk).2
      exact hb k (mem_Ioc.mpr hk')
    _ = ((clippedWindow M n h m).card : ℝ) * B := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast clippedWindow_card_le M n h m) hB

/- End windows cost at most two sets of h terms. The entire interior is
    indexed by integer starts M ≤ y < n - h. -/
set_option maxHeartbeats 2500000 in
theorem clipped_moving_energy_le {M n h : ℕ} (hh : 0 < h) (hMn : M + h ≤ n)
    (b : ℕ → ℂ) (B : ℝ) (hB : 0 ≤ B) (hb : ∀ k ∈ Ioc M n, ‖b k‖ ≤ B) :
    (∑ m ∈ range (n + 1 + h),
        ‖GoldbachWindow.moving (n + 1) h (clippedPrefix M n b) m‖^2) ≤
      (∑ y ∈ Ico M (n - h), ‖∑ k ∈ Ioc y (y + h), b k‖^2) +
        2 * (h : ℝ)^3 * B^2 := by
  let energy (m : ℕ) := ‖GoldbachWindow.moving (n + 1) h (clippedPrefix M n b) m‖^2
  have hSplit :
      (∑ m ∈ range (n + 1 + h), energy m) =
        (∑ m ∈ Ico 0 (M + 1), energy m) +
        (∑ m ∈ Ico (M + 1) (M + h), energy m) +
        (∑ m ∈ Ico (M + h) n, energy m) +
        (∑ m ∈ Ico n (n + h), energy m) +
        (∑ m ∈ Ico (n + h) (n + 1 + h), energy m) := by
    rw [Finset.sum_Ico_consecutive energy (by omega : 0 ≤ M + 1)
          (by omega : M + 1 ≤ M + h),
        Finset.sum_Ico_consecutive energy (by omega : 0 ≤ M + h) hMn,
        Finset.sum_Ico_consecutive energy (by omega : 0 ≤ n) (by omega : n ≤ n + h),
        Finset.sum_Ico_consecutive energy (by omega : 0 ≤ n + h)
          (by omega : n + h ≤ n + 1 + h), Nat.Ico_zero_eq_range]
  have hFirst : (∑ m ∈ Ico 0 (M + 1), energy m) = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    have hm' := (mem_Ico.mp hm).2
    simp only [energy, moving_clipped_eq_zero (Or.inl (by omega : m ≤ M)), norm_zero, zero_pow
      (by decide : 2 ≠ 0)]
  have hLast : (∑ m ∈ Ico (n + h) (n + 1 + h), energy m) = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    simp only [energy, moving_clipped_eq_zero (Or.inr (mem_Ico.mp hm).1), norm_zero,
      zero_pow (by decide : 2 ≠ 0)]
  have hMiddle :
      (∑ m ∈ Ico (M + h) n, energy m) =
        ∑ y ∈ Ico M (n - h), ‖∑ k ∈ Ioc y (y + h), b k‖^2 := by
    have hShift : n - h + h = n := by omega
    have hTranslate := Finset.sum_Ico_add' energy M (n - h) h
    rw [hShift] at hTranslate
    calc
      _ = ∑ y ∈ Ico M (n - h), energy (y + h) := hTranslate.symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro y hy
        have hy' := mem_Ico.mp hy
        simp only [energy, moving_clipped_of_interior hy'.1 (by omega : y + h ≤ n)]
  have hEdges (u v : ℕ) (hLen : v - u ≤ h) :
      (∑ m ∈ Ico u v, energy m) ≤ (h : ℝ) * ((h : ℝ) * B)^2 := by
    calc
      _ ≤ ∑ _m ∈ Ico u v, ((h : ℝ) * B)^2 := by
        apply Finset.sum_le_sum
        intro m _
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_moving_clipped_le b B hB hb m) 2
      _ = (((Ico u v).card : ℕ) : ℝ) * ((h : ℝ) * B)^2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast ((Nat.card_Ico u v).trans_le hLen))
        (sq_nonneg _)
  change (∑ m ∈ range (n + 1 + h), energy m) ≤ _
  rw [hSplit, hFirst, hLast, hMiddle, zero_add, add_zero]
  calc
    _ ≤ (∑ y ∈ Ico M (n - h), ‖∑ k ∈ Ioc y (y + h), b k‖^2) +
        ((h : ℝ) * ((h : ℝ) * B)^2 + (h : ℝ) * ((h : ℝ) * B)^2) := by
      linarith only [hEdges (M + 1) (M + h) (by omega), hEdges n (n + h) (by omega)]
    _ = _ := by ring

/- The same real starting-point convention as the twisted short-window formula. -/
set_option maxHeartbeats 2500000 in
def shortWindow (h : ℕ) (b : ℕ → ℂ) (y : ℝ) : ℂ :=
  ∑ k ∈ V2h.V9a h y, b k

set_option maxHeartbeats 2500000 in
theorem shortWindow_norm_sq_intervalIntegrable (a b h : ℕ) (hab : a ≤ b)
    (f : ℕ → ℂ) :
    IntervalIntegrable (fun y => ‖shortWindow h f y‖^2) volume (a : ℝ) (b : ℝ) := by
  change IntervalIntegrable (fun y : ℝ => (fun r : ℕ => ‖∑ k ∈ Ioc r (r+h), f k‖^2) ⌊y⌋₊)
    volume (a : ℝ) (b : ℝ)
  exact IntervalIntegrable.trans_iterate_Ico (a := fun r : ℕ => (r : ℝ)) hab
    (fun r _ => V2h.V1ao (fun u => ‖∑ k ∈ Ioc u (u+h), f k‖^2) r)

/- Conversion to Fourier energy for the clipped sequence, including both end costs. -/
set_option maxHeartbeats 2500000 in
theorem clipped_fourier_le_window {M n h : ℕ} (hh : 0 < h) (hMn : M+h ≤ n)
    (r : ℝ) (hr : 0 ≤ r) (hRadius : 6 * (h : ℝ) * r ≤ 1)
    (b : ℕ → ℂ) (B : ℝ) (hB : 0 ≤ B) (hb : ∀ k ∈ Ioc M n, ‖b k‖ ≤ B) :
    (h : ℝ)^2 / 4 *
        (∫ t in (-r)..r, ‖GoldbachWindow.poly (n + 1) (clippedPrefix M n b) t‖^2) ≤
      (∫ y in (M : ℝ)..((n - h : ℕ) : ℝ), ‖shortWindow h b y‖^2) +
        2 * (h : ℝ)^3 * B^2 := by
  have hEnergy := (GoldbachWindow.low_frequency_le (n + 1) h
    (clippedPrefix M n b) r hh hr hRadius).trans
    (clipped_moving_energy_le hh hMn b B hB hb)
  exact hEnergy.trans_eq (congrArg (fun x : ℝ => x + 2 * (h : ℝ)^3 * B^2) <|
    V2h.V8z (fun y => ‖∑ k ∈ Ioc y (y + h), b k‖^2) (by omega : M ≤ n-h))

end PacketClippedFixedWindow

namespace PacketClippedFixedWindow

/- Backward average of the antiderivative \(u^\rho/\rho\). -/
set_option maxHeartbeats 2500000 in
def smoothedPower (d : ℝ) (ρ : ℂ) (y : ℝ) : ℂ :=
  V6i.V3q (fun u : ℝ => (u : ℂ)^ρ / ρ) d y

/- The coefficient at an integer is the difference of two averaged antiderivatives. -/
set_option maxHeartbeats 2500000 in
def smoothedMode (d : ℝ) (ρ : ℂ) (m : ℕ) : ℂ :=
  smoothedPower d ρ (m : ℝ) - smoothedPower d ρ ((m : ℝ) - 1)

set_option maxHeartbeats 2500000 in
private theorem power_div_continuousOn (ρ : ℂ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun u : ℝ => (u : ℂ)^ρ / ρ) (Set.Icc a b) := by
  intro u hu
  exact ((Complex.continuousAt_ofReal_cpow_const u ρ
    (Or.inr (ha.trans_le hu.1).ne')).div_const ρ).continuousWithinAt

set_option maxHeartbeats 2500000 in
theorem smoothedPower_difference (d y h : ℝ) (ρ : ℂ) (hd : 0 < d)
    (hy : d < y) (hh : 0 ≤ h) :
    smoothedPower d ρ (y+h) - smoothedPower d ρ y =
      V6i.V3q (fun u => V1e.Ve u h ρ) d y := by
  have hOrd : y-d ≤ y := by linarith
  have hC₀ : ContinuousOn (fun u : ℝ => (u : ℂ)^ρ / ρ) (Set.Icc (y-d) y) :=
    power_div_continuousOn ρ (sub_pos.mpr hy)
  have hC₁ : ContinuousOn (fun u : ℝ => ((u+h : ℝ) : ℂ)^ρ / ρ) (Set.Icc (y-d) y) := by
    have hc := power_div_continuousOn ρ (a := y-d+h) (b := y+h) (by linarith : 0 < y-d+h)
    have hcont : Continuous (fun u : ℝ => u+h) := continuous_id.add continuous_const
    refine hc.comp hcont.continuousOn ?_
    intro u hu
    change y-d+h ≤ u+h ∧ u+h ≤ y+h
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hShift :
      (∫ u in y-d..y, ((u+h : ℝ) : ℂ)^ρ / ρ) =
        ∫ u in y+h-d..y+h, (u : ℂ)^ρ / ρ := by
    simpa only [show y-d+h = y+h-d by ring] using
      (intervalIntegral.integral_comp_add_right (a := y-d) (b := y)
         (fun u : ℝ => (u : ℂ)^ρ / ρ) h)
  unfold smoothedPower V6i.V3q
  rw [← mul_sub, ← hShift, ← intervalIntegral.integral_sub
    (hC₁.intervalIntegrable_of_Icc hOrd) (hC₀.intervalIntegrable_of_Icc hOrd)]
  congr 1
  apply intervalIntegral.integral_congr
  intro u _
  simp only [V1e.Ve, sub_div]

set_option maxHeartbeats 2500000 in
private theorem norm_zero_window_le {y h : ℝ} (ρ : ℂ)
    (hy : 1 ≤ y) (hh : 0 ≤ h) (hρ₀ : 0 < ρ.re) (hρ₁ : ρ.re ≤ 1) :
    ‖V1e.Ve y h ρ‖ ≤ h := by
  rw [V1e.Vmc y h ρ hρ₀]
  have hPoint (u : ℝ) (hu : u ∈ Set.uIoc y (y+h)) : ‖(u : ℂ)^(ρ-1)‖ ≤ 1 := by
    rw [Set.uIoc_of_le (by linarith : y ≤ y+h)] at hu
    have hu₁ : 1 ≤ u := hy.trans hu.1.le
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hu₁)]
    have hExponent : (ρ-1).re ≤ 0 := by
      simpa only [Complex.sub_re, Complex.one_re, sub_nonpos] using hρ₁
    exact (Real.rpow_le_rpow_of_exponent_le hu₁ hExponent).trans_eq (Real.rpow_zero u)
  simpa only [add_sub_cancel_left, abs_of_nonneg hh, one_mul] using
    intervalIntegral.norm_integral_le_of_norm_le_const hPoint

set_option maxHeartbeats 2500000 in
theorem norm_smoothedPower_difference_le (d y h : ℝ) (ρ : ℂ) (hd : 0 < d)
    (hy : 1+d ≤ y) (hh : 0 ≤ h) (hρ₀ : 0 < ρ.re) (hρ₁ : ρ.re ≤ 1) :
    ‖smoothedPower d ρ (y+h) - smoothedPower d ρ y‖ ≤ h := by
  rw [smoothedPower_difference d y h ρ hd (by linarith) hh]
  have hPoint (u : ℝ) (hu : u ∈ Set.uIoc (y-d) y) : ‖V1e.Ve u h ρ‖ ≤ h := by
    rw [Set.uIoc_of_le (by linarith : y-d ≤ y)] at hu
    exact norm_zero_window_le ρ (by linarith [hu.1]) hh hρ₀ hρ₁
  have hIntegral :
      ‖∫ u in y-d..y, V1e.Ve u h ρ‖ ≤ h*d := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const hPoint
    simpa only [sub_sub_cancel, abs_of_pos hd] using hb
  unfold V6i.V3q
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
  calc
    _ ≤ d⁻¹ * (h*d) := mul_le_mul_of_nonneg_left hIntegral (inv_nonneg.mpr hd.le)
    _ = h := by field_simp [hd.ne']

set_option maxHeartbeats 2500000 in
theorem norm_smoothedMode_le (d : ℝ) (ρ : ℂ) (m : ℕ) (hd : 0 < d)
    (hm : 1+d ≤ (m : ℝ)-1) (hρ₀ : 0 < ρ.re) (hρ₁ : ρ.re ≤ 1) :
    ‖smoothedMode d ρ m‖ ≤ 1 := by
  simpa only [smoothedMode, sub_add_cancel] using
    norm_smoothedPower_difference_le d ((m : ℝ)-1) 1 ρ hd hm (by norm_num) hρ₀ hρ₁

set_option maxHeartbeats 2500000 in
theorem sum_smoothedMode (d : ℝ) (ρ : ℂ) (y h : ℕ) :
    (∑ m ∈ Ioc y (y+h), smoothedMode d ρ m) =
      smoothedPower d ρ ((y : ℝ)+h) - smoothedPower d ρ (y : ℝ) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hTop : y + h.succ = y+h+1 := by omega
    rw [hTop, Finset.sum_Ioc_succ_top (by omega : y ≤ y+h), ih]
    unfold smoothedMode
    have hPrev : ((y+h+1 : ℕ) : ℝ)-1 = (y : ℝ)+h := by push_cast; ring
    have hLast : ((y+h+1 : ℕ) : ℝ) = (y : ℝ)+(h.succ : ℕ) := by
      exact_mod_cast hTop.symm
    rw [hPrev, hLast]
    abel

/- The smoothed correction from a finite family of zero copies. -/
set_option maxHeartbeats 2500000 in
def smoothedCorrection {ι : Type*} (d h : ℝ) (S : Finset ι) (ρ : ι → ℂ)
    (y : ℝ) : ℂ :=
  ∑ i ∈ S, (smoothedPower d (ρ i) (y+h) - smoothedPower d (ρ i) y)

set_option maxHeartbeats 2500000 in
theorem smoothedCorrection_eq_explicit {ι : Type*} (d h : ℝ)
    (S : Finset ι) (ρ : ι → ℂ) (y : ℝ)
    (hd : 0 < d) (hy : d < y) (hh : 0 ≤ h) :
    smoothedCorrection d h S ρ y =
      V6i.V3q (fun u => ∑ i ∈ S, V1e.Ve u h (ρ i)) d y := by
  unfold smoothedCorrection
  simp_rw [smoothedPower_difference d y h _ hd hy hh]
  unfold V6i.V3q
  rw [intervalIntegral.integral_finsetSum, Finset.mul_sum]
  intro i hi
  apply ContinuousOn.intervalIntegrable_of_Icc (by linarith)
  intro u hu
  have hu₀ : 0 < u := by linarith [hu.1]
  have huh : 0 < u+h := by linarith
  have hc₀ := Complex.continuousAt_ofReal_cpow_const u (ρ i) (Or.inr hu₀.ne')
  have hc₁ := (Complex.continuousAt_ofReal_cpow_const (u+h) (ρ i) (Or.inr huh.ne')).comp
    (f := fun x : ℝ => x+h) (continuousAt_id.add_const h)
  exact ((hc₁.sub hc₀).div_const (ρ i)).continuousWithinAt

set_option maxHeartbeats 2500000 in
theorem shortWindow_corrected_eq {ι : Type*} (d : ℝ) (h : ℕ)
    (S : Finset ι) (ρ : ι → ℂ) (b : ℕ → ℂ) (y : ℝ) :
    shortWindow h (fun m => b m + ∑ i ∈ S, smoothedMode d (ρ i) m) y =
      shortWindow h b y + smoothedCorrection d h S ρ (⌊y⌋₊ : ℝ) := by
  unfold shortWindow smoothedCorrection
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => sum_smoothedMode d (ρ i) ⌊y⌋₊ h)

set_option maxHeartbeats 2500000 in
theorem norm_smoothedCorrection_sub_le {ι : Type*} (d h : ℝ)
    (S : Finset ι) (ρ : ι → ℂ) (x y : ℝ) (hd : 0 < d) (hh : 0 ≤ h)
    (hx : 1+d ≤ x) (hxy : x ≤ y)
    (hρ₀ : ∀ i ∈ S, 0 < (ρ i).re) (hρ₁ : ∀ i ∈ S, (ρ i).re ≤ 1) :
    ‖smoothedCorrection d h S ρ x - smoothedCorrection d h S ρ y‖ ≤
      2 * (S.card : ℝ) * (y-x) := by
  unfold smoothedCorrection
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ S, ‖(smoothedPower d (ρ i) (x+h) - smoothedPower d (ρ i) x) -
                (smoothedPower d (ρ i) (y+h) - smoothedPower d (ρ i) y)‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ S, 2 * (y-x) := by
      apply Finset.sum_le_sum
      intro i hi
      have h₁ := norm_smoothedPower_difference_le d x (y-x) (ρ i) hd hx
        (sub_nonneg.mpr hxy) (hρ₀ i hi) (hρ₁ i hi)
      have h₂ := norm_smoothedPower_difference_le d (x+h) (y-x) (ρ i) hd
        (by linarith) (sub_nonneg.mpr hxy) (hρ₀ i hi) (hρ₁ i hi)
      rw [show x+(y-x)=y by ring] at h₁
      rw [show x+h+(y-x)=y+h by ring] at h₂
      rw [show (smoothedPower d (ρ i) (x+h) - smoothedPower d (ρ i) x) -
          (smoothedPower d (ρ i) (y+h) - smoothedPower d (ρ i) y) =
          (smoothedPower d (ρ i) y - smoothedPower d (ρ i) x) -
          (smoothedPower d (ρ i) (y+h) - smoothedPower d (ρ i) (x+h)) by abel]
      exact (norm_sub_le _ _).trans (by linarith only [h₁, h₂])
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

set_option maxHeartbeats 2500000 in
private theorem smoothedCorrection_continuousOn {ι : Type*} (d h : ℝ)
    (S : Finset ι) (ρ : ι → ℂ) (hd : 0 < d) (hh : 0 ≤ h)
    (hρ₀ : ∀ i ∈ S, 0 < (ρ i).re) (hρ₁ : ∀ i ∈ S, (ρ i).re ≤ 1) :
    ContinuousOn (smoothedCorrection d h S ρ) (Set.Ici (1+d)) := by
  have hLip : LipschitzOnWith (2 * (S.card : NNReal)) (smoothedCorrection d h S ρ) (Set.Ici (1+d)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [dist_eq_norm, Real.dist_eq, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast]
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
      exact norm_smoothedCorrection_sub_le d h S ρ x y hd hh hx hxy hρ₀ hρ₁
    · rw [norm_sub_rev, abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact norm_smoothedCorrection_sub_le d h S ρ y x hd hh hy hyx hρ₀ hρ₁
  exact hLip.continuousOn

set_option maxHeartbeats 2500000 in
private theorem shortWindow_smoothed_norm_sq_integrable {ι : Type*} (a b h : ℕ) (hab : a ≤ b)
    (d : ℝ) (S : Finset ι) (ρ : ι → ℂ) (f : ℕ → ℂ) (hd : 0 < d) (ha : 1+d ≤ (a : ℝ))
    (hρ₀ : ∀ i ∈ S, 0 < (ρ i).re) (hρ₁ : ∀ i ∈ S, (ρ i).re ≤ 1) :
    IntervalIntegrable (fun y => ‖shortWindow h f y + smoothedCorrection d h S ρ y‖^2)
      volume (a : ℝ) (b : ℝ) := by
  have hc := smoothedCorrection_continuousOn d (h : ℝ) S ρ hd (Nat.cast_nonneg h) hρ₀ hρ₁
  refine IntervalIntegrable.trans_iterate_Ico (a := fun r : ℕ => (r : ℝ)) hab ?_
  intro j hj
  have hj₀ : (a : ℝ) ≤ j := by exact_mod_cast (Set.mem_Ico.mp hj).1
  have hj₁ : (j : ℝ) ≤ ((j+1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
  have hcc := ((continuousOn_const.add (hc.mono
    (fun u hu => ha.trans (hj₀.trans hu.1)))) :
      ContinuousOn (fun y => shortWindow h f (j : ℝ) + smoothedCorrection d h S ρ y)
        (Set.Icc (j : ℝ) ((j+1 : ℕ) : ℝ)))
  apply ((hcc.norm.pow 2).intervalIntegrable_of_Icc hj₁).congr_uIoo
  intro y hy
  rw [Set.uIoo_of_le hj₁] at hy
  have hy' : ⌊y⌋₊ = j := V2h.V11e ⟨hy.1.le, hy.2⟩
  simp only [Pi.pow_apply, Pi.add_apply, shortWindow, V2h.V9a, Nat.floor_natCast, hy']

/- Fourier energy after clipping and adding the discrete smoothed near-zero coefficients.
    The floor displacement and the two end pieces have separate explicit budgets. -/
set_option maxHeartbeats 2500000 in
theorem clipped_corrected_fourier_le {ι : Type*} {M n h : ℕ}
    (hh : 0 < h) (hMn : M+h ≤ n) (d r : ℝ) (hd : 0 < d) (hM : 1+d ≤ (M : ℝ))
    (hr : 0 ≤ r) (hRadius : 6 * (h : ℝ) * r ≤ 1)
    (S : Finset ι) (ρ : ι → ℂ) (hρ₀ : ∀ i ∈ S, 0 < (ρ i).re)
    (hρ₁ : ∀ i ∈ S, (ρ i).re ≤ 1)
    (b : ℕ → ℂ) (B : ℝ) (hB : 0 ≤ B) (hb : ∀ k ∈ Ioc M n, ‖b k‖ ≤ B) :
    (h : ℝ)^2 / 4 *
        (∫ t in (-r)..r, ‖GoldbachWindow.poly (n + 1)
          (clippedPrefix M n (fun m => b m + ∑ i ∈ S, smoothedMode d (ρ i) m)) t‖^2) ≤
      2 * (∫ y in (M : ℝ)..((n-h : ℕ) : ℝ),
        ‖shortWindow h b y + V6i.V3q (fun u => ∑ i ∈ S, V1e.Ve u (h : ℝ) (ρ i)) d y‖^2) +
        8 * (n : ℝ) * (S.card : ℝ)^2 + 2 * (h : ℝ)^3 * (B + (S.card : ℝ))^2 := by
  let corrected (m : ℕ) := b m + ∑ i ∈ S, smoothedMode d (ρ i) m
  let window (y : ℝ) := shortWindow h b y + smoothedCorrection d (h : ℝ) S ρ y
  let a := (M : ℝ)
  let c := ((n-h : ℕ) : ℝ)
  let copies := (S.card : ℝ)
  have hCopies : 0 ≤ copies := Nat.cast_nonneg _
  have hacNat : M ≤ n-h := by omega
  have hac : a ≤ c := by
    change (M : ℝ) ≤ ((n-h : ℕ) : ℝ)
    exact_mod_cast hacNat
  have hcN : c ≤ (n : ℝ) := by
    change ((n-h : ℕ) : ℝ) ≤ (n : ℝ)
    exact_mod_cast Nat.sub_le n h
  have hBound (m : ℕ) (hm : m ∈ Ioc M n) : ‖corrected m‖ ≤ B+copies := by
    have hm' : (M : ℝ) ≤ (m : ℝ)-1 := by
      have hNat : M+1 ≤ m := (mem_Ioc.mp hm).1
      have hCast : (M : ℝ)+1 ≤ m := by exact_mod_cast hNat
      linarith
    calc
      _ ≤ ‖b m‖ + ‖∑ i ∈ S, smoothedMode d (ρ i) m‖ := norm_add_le _ _
      _ ≤ B + ∑ i ∈ S, ‖smoothedMode d (ρ i) m‖ := add_le_add (hb m hm) (norm_sum_le _ _)
      _ ≤ B + ∑ _i ∈ S, (1 : ℝ)  := add_le_add le_rfl
        (Finset.sum_le_sum (fun i hi =>
          norm_smoothedMode_le d (ρ i) m hd (hM.trans hm') (hρ₀ i hi) (hρ₁ i hi)))
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hBase := clipped_fourier_le_window hh hMn r hr hRadius corrected (B+copies)
    (add_nonneg hB hCopies) hBound
  have hInt : IntervalIntegrable (fun y => ‖window y‖^2) volume a c :=
    shortWindow_smoothed_norm_sq_integrable M (n-h) h hacNat d S ρ b hd hM hρ₀ hρ₁
  have hError (y : ℝ) (hy : y ∈ Set.Icc a c) : ‖shortWindow h corrected y - window y‖ ≤
      2*copies := by
    have hy₀ : 0 ≤ y := (Nat.cast_nonneg M).trans hy.1
    have hyNat : M ≤ ⌊y⌋₊ := Nat.le_floor (show (M : ℝ) ≤ y from hy.1)
    have hyF : (M : ℝ) ≤ ((⌊y⌋₊ : ℕ) : ℝ) := by exact_mod_cast hyNat
    have hFy : ((⌊y⌋₊ : ℕ) : ℝ) ≤ y := Nat.floor_le hy₀
    have hStep : y-((⌊y⌋₊ : ℕ) : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one y]
    have hCorr := norm_smoothedCorrection_sub_le d (h : ℝ) S ρ
      (⌊y⌋₊ : ℝ) y hd (Nat.cast_nonneg h) (hM.trans hyF) hFy hρ₀ hρ₁
    change ‖shortWindow h (fun m => b m + ∑ i ∈ S, smoothedMode d (ρ i) m) y -
      (shortWindow h b y + smoothedCorrection d (h : ℝ) S ρ y)‖ ≤ 2*copies
    rw [shortWindow_corrected_eq, add_sub_add_left_eq_sub]
    exact hCorr.trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hStep
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hCopies))
  have hPoint (y : ℝ) (hy : y ∈ Set.Icc a c) :
      ‖shortWindow h corrected y‖^2 ≤ 2*‖window y‖^2 + 8*copies^2 := by
    have h := V1e.V1ws (shortWindow h corrected y - window y) (-window y)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at h
    have hSq := pow_le_pow_left₀ (norm_nonneg _) (hError y hy) 2
    nlinarith only [h, hSq]
  have hIntegral : (∫ y in a..c, ‖shortWindow h corrected y‖^2) ≤
      2 * (∫ y in a..c, ‖window y‖^2) + 8 * (n : ℝ) * copies^2 := by
    have hCmp := intervalIntegral.integral_mono_on hac
      (shortWindow_norm_sq_intervalIntegrable M (n-h) h hacNat corrected)
      ((hInt.const_mul 2).add intervalIntegrable_const) hPoint
    rw [intervalIntegral.integral_add (hInt.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hCmp
    have hLen : c-a ≤ n := by dsimp only [a]; linarith [Nat.cast_nonneg (α := ℝ) M]
    calc
      _ ≤ _ := hCmp
      _ ≤ _ := by
        have hTerm := mul_le_mul_of_nonneg_right hLen (by positivity : 0 ≤ 8*copies^2)
        linarith only [hTerm]
  have hExplicit : (∫ y in a..c, ‖window y‖^2) =
      ∫ y in a..c,
        ‖shortWindow h b y + V6i.V3q (fun u => ∑ i ∈ S, V1e.Ve u (h : ℝ) (ρ i)) d y‖^2 := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le hac] at hy
    dsimp only [window]
    exact congrArg (fun z : ℂ => ‖shortWindow h b y + z‖^2)
      (smoothedCorrection_eq_explicit d (h : ℝ) S ρ y hd (by linarith [hy.1])
        (Nat.cast_nonneg h))
  rw [hExplicit] at hIntegral
  exact hBase.trans (add_le_add hIntegral (le_refl _))

end PacketClippedFixedWindow


namespace PacketClippedFixedWindow

set_option maxHeartbeats 2500000 in
theorem shortWindow_primitive (χ : OAI.Ostmann.PrimitiveComplexCharacter) (h : ℕ) (y : ℝ) :
    shortWindow h (OAI.Ostmann.Vl χ) y = V7e.V4q χ h y := rfl

set_option maxHeartbeats 2500000 in
theorem shortWindow_principal (h : ℕ) (y : ℝ) :
    shortWindow h (fun m => OAI.Ostmann.V1n m - 1) y = V7e.V42 h y := by
  rw [shortWindow, V7e.V42, Finset.sum_sub_distrib, Finset.sum_const, V2h.V20b, nsmul_one]

/- The Fourier polynomial of the corrected sequence is the original
    clipped polynomial plus the transform of each clipped zero mode. -/
set_option maxHeartbeats 2500000 in
theorem poly_clipped_add_modes {ι : Type*} (M n : ℕ) (d : ℝ)
    (S : Finset ι) (ρ : ι → ℂ) (b : ℕ → ℂ) (t : ℝ) :
    GoldbachWindow.poly (n+1)
        (clippedPrefix M n (fun m => b m + ∑ i ∈ S, smoothedMode d (ρ i) m)) t =
      GoldbachWindow.poly (n+1) (clippedPrefix M n b) t +
        ∑ i ∈ S, GoldbachWindow.poly (n+1) (clippedPrefix M n (smoothedMode d (ρ i))) t := by
  have hCoeff (m : ℕ) :
      clippedPrefix M n (fun k => b k + ∑ i ∈ S, smoothedMode d (ρ i) k) m =
        clippedPrefix M n b m + ∑ i ∈ S, clippedPrefix M n (smoothedMode d (ρ i)) m := by
    by_cases hm : M < m ∧ m ≤ n
    · simp only [clippedPrefix, ite_eq_left hm]
    · simp only [clippedPrefix, ite_eq_right hm, Finset.sum_const_zero, add_zero]
  simp only [GoldbachWindow.poly, hCoeff, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]

/- Parseval bounds each clipped mode by the length scale of its integer support. -/
set_option maxHeartbeats 2500000 in
theorem smoothedMode_full_energy_le (M n : ℕ) (d : ℝ) (ρ : ℂ) (hd : 0 < d)
    (hM : 1+d ≤ (M : ℝ)) (hρ₀ : 0 < ρ.re) (hρ₁ : ρ.re ≤ 1) :
    (∫ t in (0 : ℝ)..1,
        ‖GoldbachWindow.poly (n+1) (clippedPrefix M n (smoothedMode d ρ)) t‖^2) ≤ (n : ℝ) := by
  rw [GoldbachWindow.parseval]
  have hSum :
      (∑ k ∈ range (n+1), ‖clippedPrefix M n (smoothedMode d ρ) k‖^2) =
        ∑ k ∈ Ioc M n, ‖smoothedMode d ρ k‖^2 := by
    simp_rw [clippedPrefix, apply_ite (fun z : ℂ => ‖z‖^2), norm_zero,
      zero_pow (by decide : 2 ≠ 0)]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext k
    simp only [mem_filter, mem_range, mem_Ioc]
    omega
  rw [hSum]
  calc
    _ ≤ ∑ _k ∈ Ioc M n, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' : (M : ℝ) ≤ (k : ℝ)-1 := by
        have hNat : M+1 ≤ k := (mem_Ioc.mp hk).1
        have hCast : (M : ℝ)+1 ≤ k := by exact_mod_cast hNat
        linarith
      simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _)
        (norm_smoothedMode_le d ρ k hd (hM.trans hk') hρ₀ hρ₁) 2
    _ = ((Ioc M n).card : ℝ) := by simp
    _ ≤ _ := by exact_mod_cast ((Nat.card_Ioc M n).trans_le (Nat.sub_le n M))

end PacketClippedFixedWindow

end
end

section
section

open Finset MeasureTheory
open scoped BigOperators Interval

noncomputable section
namespace PacketPrimitiveWindowBand

open PacketClippedFixedWindow

/- The backward average of the additive short window for a prescribed set of zero copies. -/
set_option maxHeartbeats 2500000 in
def zeroWindow {ι : Type*} (d : ℝ) (h : ℕ) (S : Finset ι) (ρ : ι → ℂ) (y : ℝ) : ℂ :=
  V6i.V3q (fun u => ∑ i ∈ S, V1e.Ve u (h : ℝ) (ρ i)) d y

/- The Fourier series of the clipped original coefficients plus the clipped near modes. -/
set_option maxHeartbeats 2500000 in
def correctedFourier {ι : Type*} (M n : ℕ) (d : ℝ) (S : Finset ι) (ρ : ι → ℂ)
    (b : ℕ → ℂ) (t : ℝ) : ℂ :=
  GoldbachWindow.poly (n+1)
    (clippedPrefix M n (fun m => b m + ∑ i ∈ S, smoothedMode d (ρ i) m)) t

set_option maxHeartbeats 2500000 in
private theorem window_zero_norm_sq_integrable {ι : Type*} (a b h : ℕ) (hab : a ≤ b)
    (d : ℝ) (S : Finset ι) (ρ : ι → ℂ) (f : ℕ → ℂ) (hd : 0 < d)
    (ha : 1+d ≤ (a : ℝ))
    (hρ₀ : ∀ i ∈ S, 0 < (ρ i).re) (hρ₁ : ∀ i ∈ S, (ρ i).re ≤ 1) :
    IntervalIntegrable (fun y => ‖shortWindow h f y + zeroWindow d h S ρ y‖^2)
      volume (a : ℝ) (b : ℝ) := by
  apply (PacketClippedFixedWindow.shortWindow_smoothed_norm_sq_integrable
    a b h hab d S ρ f hd ha hρ₀ hρ₁).congr_uIoo
  intro y hy
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  rw [Set.uIoo_of_le hab'] at hy
  exact congrArg (fun z : ℂ => ‖shortWindow h f y + z‖^2)
    (smoothedCorrection_eq_explicit d (h : ℝ) S ρ y hd (by linarith [hy.1]) (Nat.cast_nonneg h))

set_option maxHeartbeats 2500000 in
theorem window_zero_norm_sq_integrable_of_zero {ι : Type*} (a b h : ℕ) (hab : a ≤ b)
    (d : ℝ) (S : Finset ι) (ρ : ι → ℂ) (hd : 0 < d) (ha : 1+d ≤ (a : ℝ))
    (hρ₀ : ∀ i ∈ S, 0 < (ρ i).re) (hρ₁ : ∀ i ∈ S, (ρ i).re ≤ 1) :
    IntervalIntegrable (fun y => ‖zeroWindow d h S ρ y‖^2)
      volume (a : ℝ) (b : ℝ) := by
  simpa only [shortWindow, Finset.sum_const_zero, zero_add] using
    window_zero_norm_sq_integrable a b h hab d S ρ (fun _ => 0) hd ha hρ₀ hρ₁

set_option maxHeartbeats 2500000 in
theorem zeroWindow_split {ι : Type*} [DecidableEq ι] (d : ℝ) (h : ℕ)
    (S T : Finset ι) (hT : T ⊆ S) (ρ : ι → ℂ) (y : ℝ) (hd : 0 < d) (hy : d < y) :
    zeroWindow d h S ρ y = zeroWindow d h (S \ T) ρ y + zeroWindow d h T ρ y := by
  unfold zeroWindow
  simp_rw [← smoothedCorrection_eq_explicit d (h : ℝ) _ ρ y hd hy (Nat.cast_nonneg h)]
  unfold smoothedCorrection
  exact (Finset.sum_sdiff hT).symm

set_option maxHeartbeats 2500000 in
private theorem sum_cards_sq_le {κ ι : Type*} (F : Finset κ) (S : κ → Finset ι)
    (C : ℝ) (hC : (∑ f ∈ F, ((S f).card : ℝ)) ≤ C) :
    (∑ f ∈ F, ((S f).card : ℝ)^2) ≤ C^2 := by
  let total := ∑ f ∈ F, ((S f).card : ℝ)
  have hTotal : 0 ≤ total := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hSingle (f : κ) (hf : f ∈ F) : ((S f).card : ℝ) ≤ total := by
    change ((S f).card : ℝ) ≤ ∑ i ∈ F, ((S i).card : ℝ)
    exact Finset.single_le_sum (fun i _ => Nat.cast_nonneg (S i).card) hf
  calc
    _ ≤ ∑ f ∈ F, ((S f).card : ℝ) * total := by
      apply Finset.sum_le_sum
      intro f hf
      simpa only [pow_two] using
        mul_le_mul_of_nonneg_left (hSingle f hf) (Nat.cast_nonneg (α := ℝ) (S f).card)
    _ = total^2 := by rw [← Finset.sum_mul, pow_two]
    _ ≤ C^2 := pow_le_pow_left₀ hTotal hC 2

set_option maxHeartbeats 500000 in
/- Convert the two analytic squared errors to the Fourier energy of the corrected
    coefficients. The end-window terms use the total count of near zero copies. -/
set_option maxHeartbeats 2500000 in
theorem corrected_fourier_sum_le {κ ι : Type*} [DecidableEq ι]
    (F : Finset κ) (full near : κ → Finset ι) (ρ : κ → ι → ℂ)
    (b : κ → ℕ → ℂ) {M n h : ℕ} (hh : 0 < h) (hMn : M+h ≤ n)
    (d r B C K Efull Erest : ℝ) (hd : 0 < d) (hM : 1+d ≤ (M : ℝ))
    (hr : 0 ≤ r) (hRadius : 6 * (h : ℝ) * r ≤ 1) (hB : 0 ≤ B)
    (hNear : ∀ f ∈ F, near f ⊆ full f)
    (hρ : ∀ f ∈ F, ∀ i ∈ full f, 0 < (ρ f i).re ∧ (ρ f i).re ≤ 1)
    (hb : ∀ f ∈ F, ∀ k ∈ Ioc M n, ‖b f k‖ ≤ B)
    (hCards : (∑ f ∈ F, ((near f).card : ℝ)) ≤ C) (hFamily : (F.card : ℝ) ≤ K)
    (hFull : (∑ f ∈ F, ∫ y in (M : ℝ)..((n-h : ℕ) : ℝ),
      ‖shortWindow h (b f) y + zeroWindow d h (full f) (ρ f) y‖^2) ≤ Efull)
    (hRest : (∑ f ∈ F, ∫ y in (M : ℝ)..((n-h : ℕ) : ℝ),
      ‖zeroWindow d h (full f \ near f) (ρ f) y‖^2) ≤ Erest) :
    (∑ f ∈ F, ∫ t in (-r)..r, ‖correctedFourier M n d (near f) (ρ f) (b f) t‖^2) ≤
      16 * (Efull+Erest) / (h : ℝ)^2 + 32 * (n : ℝ) * C^2 / (h : ℝ)^2 +
        16 * (h : ℝ) * (K * B^2 + C^2) := by
  let a := (M : ℝ)
  let c := ((n-h : ℕ) : ℝ)
  let P (f : κ) := ∫ t in (-r)..r, ‖correctedFourier M n d (near f) (ρ f) (b f) t‖^2
  let A (f : κ) (y : ℝ) := shortWindow h (b f) y + zeroWindow d h (full f) (ρ f) y
  let Z (f : κ) (y : ℝ) := zeroWindow d h (full f \ near f) (ρ f) y
  let W (f : κ) (y : ℝ) := shortWindow h (b f) y + zeroWindow d h (near f) (ρ f) y
  let S (f : κ) := ((near f).card : ℝ)
  have hNat : M ≤ n-h := by omega
  have hac : a ≤ c := by
    change (M : ℝ) ≤ ((n-h : ℕ) : ℝ)
    exact_mod_cast hNat
  have hSumW : (∑ f ∈ F, ∫ y in a..c, ‖W f y‖^2) ≤ 2*Efull+2*Erest := by
    calc
      _ ≤ ∑ f ∈ F, (2 * (∫ y in a..c, ‖A f y‖^2) + 2 * (∫ y in a..c, ‖Z f y‖^2)) := by
        apply Finset.sum_le_sum
        intro f hf
        have hAInt : IntervalIntegrable (fun y => ‖A f y‖^2) volume a c :=
          window_zero_norm_sq_integrable M (n-h) h hNat d (full f) (ρ f) (b f) hd hM
            (fun i hi => (hρ f hf i hi).1) (fun i hi => (hρ f hf i hi).2)
        have hZInt : IntervalIntegrable (fun y => ‖Z f y‖^2) volume a c :=
          window_zero_norm_sq_integrable_of_zero M (n-h) h hNat d (full f \ near f) (ρ f) hd hM
            (fun i hi => (hρ f hf i (Finset.mem_sdiff.mp hi).1).1)
            (fun i hi => (hρ f hf i (Finset.mem_sdiff.mp hi).1).2)
        have hWInt : IntervalIntegrable (fun y => ‖W f y‖^2) volume a c :=
          window_zero_norm_sq_integrable M (n-h) h hNat d (near f) (ρ f) (b f) hd hM
            (fun i hi => (hρ f hf i (hNear f hf hi)).1)
            (fun i hi => (hρ f hf i (hNear f hf hi)).2)
        have hPoint (y : ℝ) (hy : y ∈ Set.Icc a c) :
            ‖W f y‖^2 ≤ 2*‖A f y‖^2 + 2*‖Z f y‖^2 := by
          have hdy : d < y := by
            have hyM : (M : ℝ) ≤ y := hy.1
            linarith
          have hSplit := zeroWindow_split d h (full f) (near f) (hNear f hf) (ρ f) y hd hdy
          have hEq : A f y - Z f y = W f y := by
            dsimp only [A, Z, W]
            rw [hSplit]
            abel
          simpa only [hEq] using V1e.V1ws (A f y) (Z f y)
        have hcmp := intervalIntegral.integral_mono_on hac hWInt
          ((hAInt.const_mul 2).add (hZInt.const_mul 2)) hPoint
        simpa only [intervalIntegral.integral_add (hAInt.const_mul 2) (hZInt.const_mul 2),
          intervalIntegral.integral_const_mul] using hcmp
      _ = 2*(∑ f ∈ F, ∫ y in a..c, ‖A f y‖^2) + 2*(∑ f ∈ F, ∫ y in a..c, ‖Z f y‖^2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hFull (by norm_num))
        (mul_le_mul_of_nonneg_left hRest (by norm_num))
  have hSumS : (∑ f ∈ F, (S f)^2) ≤ C^2 := sum_cards_sq_le F near C hCards
  have hEdges : (∑ f ∈ F, (B+S f)^2) ≤ 2*(K*B^2+C^2) := by
    calc
      _ ≤ ∑ f ∈ F, (2*B^2+2*(S f)^2) := by
        apply Finset.sum_le_sum
        intro f _
        nlinarith only [sq_nonneg (B-S f)]
      _ = 2 * ((F.card : ℝ)*B^2 + ∑ f ∈ F, (S f)^2) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right hFamily (sq_nonneg B)) hSumS) (by norm_num)
  have hScaled : (h : ℝ)^2/4 * (∑ f ∈ F, P f) ≤
      4*(Efull+Erest)+8*(n : ℝ)*C^2+4*(h : ℝ)^3*(K*B^2+C^2) := by
    calc
      _ = ∑ f ∈ F, ((h : ℝ)^2/4 * P f) := by rw [Finset.mul_sum]
      _ ≤ ∑ f ∈ F, (2*(∫ y in a..c, ‖W f y‖^2) + 8*(n : ℝ)*(S f)^2 +
          2*(h : ℝ)^3*(B+S f)^2) := by
        apply Finset.sum_le_sum
        intro f hf
        exact clipped_corrected_fourier_le hh hMn d r hd hM hr hRadius
          (near f) (ρ f) (fun i hi => (hρ f hf i (hNear f hf hi)).1)
          (fun i hi => (hρ f hf i (hNear f hf hi)).2) (b f) B hB (hb f hf)
      _ = 2*(∑ f ∈ F, ∫ y in a..c, ‖W f y‖^2) + 8*(n : ℝ)*(∑ f ∈ F, (S f)^2) +
          2*(h : ℝ)^3*(∑ f ∈ F, (B+S f)^2) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ 2*(2*Efull+2*Erest) + 8*(n : ℝ)*C^2 + 2*(h : ℝ)^3*(2*(K*B^2+C^2)) := by
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hSumW (by norm_num))
          (mul_le_mul_of_nonneg_left hSumS (by positivity)))
          (mul_le_mul_of_nonneg_left hEdges (by positivity))
      _ = _ := by ring
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  apply le_of_mul_le_mul_left _ (show 0 < (h : ℝ)^2/4 by positivity)
  refine hScaled.trans_eq ?_
  field_simp [hhR.ne'] <;> ring

end PacketPrimitiveWindowBand
end
end


section

open Finset MeasureTheory
open scoped BigOperators Interval

noncomputable section
namespace PacketPrimitiveWindowBand

open PacketClippedFixedWindow OAI.Ostmann

set_option maxHeartbeats 2500000 in
def smoothingLength (n : ℕ) : ℝ := (n : ℝ)^(1/4 : ℝ)

set_option maxHeartbeats 2500000 in
def ordinateCutoff (n : ℕ) : ℝ := 8*(n : ℝ)^3

set_option maxHeartbeats 2500000 in
def logScale (n : ℕ) : ℝ := 1+Real.log (n : ℝ)

set_option maxHeartbeats 2500000 in
def primitiveZeros (n : ℕ) (χ : PrimitiveComplexCharacter) : Finset ℕ :=
  (V1 χ).V14 (ordinateCutoff n)

set_option maxHeartbeats 2500000 in
private theorem smoothingLength_sq (n : ℕ) :
    (smoothingLength n)^2 = Real.sqrt n := by
  unfold smoothingLength
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (Nat.cast_nonneg (α := ℝ) n)]
  norm_num

set_option maxHeartbeats 400000 in
/- Evaluate the primitive explicit formula at X=y. Only the zero-window energy
    requires a dyadic covering of the interval of starting points. -/
set_option maxHeartbeats 2500000 in
theorem primitive_formula_uniform :
    ∃ D : ℝ, 0 < D ∧ ∀ {n Q h : ℕ} {y : ℝ}, 1 ≤ n → 1 ≤ Q →
      (Q : ℝ)^2 ≤ 8*(n : ℝ) → 4 ≤ y → y ≤ (n : ℝ) →
      (h : ℝ) ≤ y → (Q : ℝ) ≤ y → smoothingLength n ≤ y/2 →
      ∀ χ : PrimitiveComplexCharacter, χ.modulus ≤ Q →
      ‖shortWindow h (Vl χ) y +
          zeroWindow (smoothingLength n) h (primitiveZeros n χ) (V1 χ).zeros y‖ ≤
        D*smoothingLength n*logScale n := by
  obtain ⟨D,hD,hFormula⟩ := PacketFixedWindow.primitive_short_window_explicit_formula
  refine ⟨10*D,by positivity,?_⟩
  intro n Q h y hn hQ hQsq hy hyN hhY hQY hdY χ hχ
  let d := smoothingLength n
  let U := ordinateCutoff n
  let L := logScale n
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hnR
  have hnlog := Real.log_nonneg hnR
  have hy0 : 0 < y := by linarith
  have hylog : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  have hQr : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ0 := zero_lt_one.trans_le hQr
  have hQN : (Q:ℝ) ≤ n := hQY.trans hyN
  have hd1 : 1 ≤ d := Real.one_le_rpow hnR (by norm_num)
  have hd0 := zero_lt_one.trans_le hd1
  have hU2 : 2 ≤ U := by
    have hp : (1:ℝ) ≤ (n:ℝ)^3 := one_le_pow₀ hnR
    dsimp only [U, ordinateCutoff]
    linarith
  have hU0 : 0 < U := by linarith
  have hU1 : 1 ≤ U := by linarith
  have hL0 : 0 ≤ L := by dsimp only [L,logScale]; linarith
  have hylogL : Real.log y ≤ L := by
    have hle := Real.log_le_log hy0 hyN
    dsimp only [L,logScale]
    linarith
  have hLog0 : 0 ≤ Real.log ((Q:ℝ)*U) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le hQr hU1)
  have hLog : Real.log ((Q:ℝ)*U) ≤ 7*L := by
    calc
      _ ≤ Real.log (8*(n:ℝ)^4) := Real.log_le_log (mul_pos hQ0 hU0) (calc
        _ ≤ (n : ℝ)*U := mul_le_mul_of_nonneg_right hQN hU0.le
        _ = _ := by dsimp only [U, ordinateCutoff]; ring)
      _ = Real.log 8 + 4*Real.log (n:ℝ) := by
        rw [Real.log_mul (by norm_num : (8:ℝ) ≠ 0) (by positivity),
          Real.log_pow, Nat.cast_ofNat]
      _ ≤ _ := by
        dsimp only [L,logScale]
        linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8), hnlog]
  have hdSq : d^2 = Real.sqrt n := smoothingLength_sq n
  have hFirst : d*Real.log y ≤ d*L :=
    mul_le_mul_of_nonneg_left hylogL hd0.le
  have hSecond : Real.sqrt y * Real.log y / d ≤ d*L := by
    apply (div_le_iff₀ hd0).2
    calc
      _ ≤ Real.sqrt (n:ℝ)*L :=
        mul_le_mul (Real.sqrt_le_sqrt hyN) hylogL hylog (Real.sqrt_nonneg _)
      _ = _ := by rw [← hdSq]; ring
  have hTailScale : (Q:ℝ)^2 * y^2 ≤ U := by
    calc
      _ ≤ (8*(n:ℝ)) * (n:ℝ)^2 :=
        mul_le_mul hQsq (pow_le_pow_left₀ hy0.le hyN 2)
          (sq_nonneg _) (by positivity)
      _ = U := by dsimp only [U, ordinateCutoff]; ring
  have hThird : (Q:ℝ)^2*y^2*Real.log ((Q:ℝ)*U)/(d*U) ≤ 7*d*L := by
    apply (div_le_iff₀ (mul_pos hd0 hU0)).2
    calc
      _ ≤ U*(7*L) := mul_le_mul hTailScale hLog hLog0 hU0.le
      _ ≤ (U*(7*L))*d^2 := le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ hd1)
      _ = _ := by ring
  have hRaw := hFormula Q hQ y y d U h hy ⟨le_rfl,by linarith⟩ hhY hd1 hdY hU2 hQY χ hχ
  rw [shortWindow_primitive]
  change ‖V7e.V4q χ h y +
      V6i.V3q (fun u => ∑ i ∈ (V1 χ).V14 U, V1e.Ve u (h : ℝ) ((V1 χ).zeros i)) d y‖ ≤
    (10*D)*d*L
  calc
    _ ≤ D*(d*Real.log y + Real.sqrt y*Real.log y/d +
          (Q:ℝ)^2*y^2*Real.log ((Q:ℝ)*U)/(d*U)) := hRaw
    _ ≤ D*(d*L+d*L+7*d*L) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add hFirst hSecond) hThird) hD.le
    _ ≤ _ := by nlinarith only [mul_nonneg (mul_nonneg hD.le hd0.le) hL0]

end PacketPrimitiveWindowBand
end
end


section

open Filter
open scoped Topology

noncomputable section
namespace PacketPrimitiveWindowBand

set_option maxHeartbeats 2500000 in
private theorem power_times_log_le_budget {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    (hAbs : (logScale n)^(k+10) ≤ (n : ℝ)^(1/20 : ℝ)) :
    (n : ℝ)^(19/20 : ℝ)*(logScale n)^k ≤ (n : ℝ)/(logScale n)^10 := by
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hnR
  have hL : 0 < logScale n := by
    unfold logScale
    linarith [Real.log_nonneg hnR]
  apply (le_div_iff₀ (pow_pos hL 10)).2
  calc
    _ = (n:ℝ)^(19/20 : ℝ)*(logScale n)^(k+10) := by rw [pow_add]; ring
    _ ≤ (n:ℝ)^(19/20 : ℝ)*(n:ℝ)^(1/20 : ℝ) :=
      mul_le_mul_of_nonneg_left hAbs (by positivity)
    _ = (n:ℝ) := by rw [← Real.rpow_add hn0]; norm_num

set_option maxHeartbeats 2500000 in
theorem eventually_logScale_pow_le_twentieth (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, (logScale n)^k ≤ (n : ℝ)^(1/20 : ℝ) := by
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hSmall := hNat.eventually (PacketFixedWindowMoment.eventually_power_saving k
    (by norm_num : (0:ℝ) < 1/20))
  filter_upwards [eventually_ge_atTop (1 : ℕ),hSmall] with n hn hSaving
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hnR
  have hL : 0 < logScale n := by unfold logScale; linarith [Real.log_nonneg hnR]
  change (n:ℝ)^(-(1/20 : ℝ)) ≤ 1/(logScale n)^k at hSaving
  rw [Real.rpow_neg hn0.le] at hSaving
  exact (inv_le_inv₀ (Real.rpow_pos_of_pos hn0 _) (pow_pos hL _)).mp (by
    simpa only [one_div] using hSaving)

end PacketPrimitiveWindowBand
end
end


section

open Finset Filter MeasureTheory
open scoped BigOperators Interval Topology

noncomputable section
namespace PacketPrimitiveWindowBand

open OAI.Ostmann

/- The near-one zeros needing a correction, with the ordinate cutoff at 2n. -/
set_option maxHeartbeats 2500000 in
def primitiveNear (n : ℕ) (χ : PrimitiveComplexCharacter) : Finset ℕ := by
  classical
  exact (primitiveZeros n χ).filter (fun i =>
    1-PacketFixedWindowMoment.gap (n : ℝ) < ((V1 χ).zeros i).re ∧
      |((V1 χ).zeros i).im| ≤ 2*(n : ℝ))

set_option maxHeartbeats 2500000 in
theorem mem_primitiveNear {n : ℕ} {χ : PrimitiveComplexCharacter} {i : ℕ} :
    i ∈ primitiveNear n χ ↔
      i ∈ primitiveZeros n χ ∧ 1-PacketFixedWindowMoment.gap (n : ℝ) < ((V1 χ).zeros i).re ∧
      |((V1 χ).zeros i).im| ≤ 2*(n : ℝ) := by
  classical
  simp only [primitiveNear, Finset.mem_filter]

set_option maxHeartbeats 2500000 in
theorem primitiveNear_subset (n : ℕ) (χ : PrimitiveComplexCharacter) :
    primitiveNear n χ ⊆ primitiveZeros n χ := fun _ hi => mem_primitiveNear.mp hi |>.1

set_option maxHeartbeats 2500000 in
theorem primitive_remainder_real_le {n : ℕ} {χ : PrimitiveComplexCharacter} {i : ℕ}
    (hi : i ∈ primitiveZeros n χ \ primitiveNear n χ)
    (ht : |((V1 χ).zeros i).im| ≤ 2*(n : ℝ)) :
    ((V1 χ).zeros i).re ≤ 1-PacketFixedWindowMoment.gap (n : ℝ) := by
  apply le_of_not_gt
  intro hr
  exact (Finset.mem_sdiff.mp hi).2
    (mem_primitiveNear.mpr ⟨(Finset.mem_sdiff.mp hi).1,hr,ht⟩)

set_option maxHeartbeats 500000 in
theorem primitive_family_card_le (Q : ℕ) (F : Finset PrimitiveComplexCharacter)
    (hF : ∀ χ ∈ F, χ.modulus ≤ Q) :
    F.card ≤ Q^2 := by
  classical
  have hTag : (PacketWidePrimitiveDensity.nonprincipalFamily Q).card ≤ Q^2 := by
    calc
      _ ≤ Fintype.card (PacketWidePrimitiveDensity.CharacterTag Q) :=
        (Finset.card_le_card (Finset.subset_univ _)).trans_eq Finset.card_univ
      _ = ∑ r : Fin Q, Fintype.card (DirichletCharacter ℂ (r.val+1)) := Fintype.card_sigma
      _ ≤ ∑ _r : Fin Q, Q := by
        apply Finset.sum_le_sum
        intro r _
        letI : NeZero (r.val+1) := ⟨Nat.succ_ne_zero _⟩
        rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
        exact (Nat.totient_le _).trans (Nat.succ_le_of_lt r.isLt)
      _ = _ := by simp [pow_two]
  let tagged := (PacketWidePrimitiveDensity.nonprincipalFamily Q).attach.map
    (PacketFixedWindowCount.tagEmbedding Q)
  have hSubset : F ⊆ tagged :=
    fun χ hχ => PacketFixedWindowCount.mem_tagged_chars χ (hF χ hχ)
  have hTagged : tagged.card = (PacketWidePrimitiveDensity.nonprincipalFamily Q).card := by
    simp only [tagged, Finset.card_map, Finset.card_attach]
  exact ((Finset.card_le_card hSubset).trans_eq hTagged).trans hTag

set_option maxHeartbeats 600000 in
theorem eventually_primitive_near_count :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (Q : ℕ), 1 ≤ Q → Q ≤ n →
      ∀ F : Finset PrimitiveComplexCharacter, (∀ χ ∈ F, χ.modulus ≤ Q) →
      (∑ χ ∈ F, ((primitiveNear n χ).card : ℝ)) ≤ D*(logScale n)^12013 := by
  obtain ⟨C,hC,hCount⟩ := PacketFixedWindowCount.primitive_capped_count
  refine ⟨C*7^13,mul_pos (zero_lt_one.trans_le hC) (by positivity),?_⟩
  filter_upwards [PacketFixedWindowMoment.eventually_window_scale] with n hScale
  obtain ⟨hn,hLog,hGap,_,_⟩ := hScale
  intro Q hQ hQn F hF
  let x := (n : ℝ)
  let g := PacketFixedWindowMoment.gap x
  let L := logScale n
  let B := (Q:ℝ)^2*(2*x+1)
  let s : ℝ := 12/5+1/1000
  have hx : 1 ≤ x := by dsimp only [x]; exact_mod_cast hn
  have hx0 := zero_lt_one.trans_le hx
  have hQr : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have hQn' : (Q:ℝ) ≤ x := by dsimp only [x]; exact_mod_cast hQn
  have hLog0 : 0 < Real.log x := by change 0 < Real.log (n:ℝ); linarith
  have hLog1 : 1 ≤ Real.log x := by change 1 ≤ Real.log (n:ℝ); linarith
  have hLogLog : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hLog1
  have hg : 0 ≤ g := by
    dsimp only [g,PacketFixedWindowMoment.gap]
    exact div_nonneg (mul_nonneg (by norm_num) hLogLog) hLog0.le
  have hs : 0 ≤ s := by dsimp only [s]; norm_num
  have hT : 2 ≤ 2*x := by linarith
  have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hQr)
    (by linarith)
  have hB0 := zero_lt_one.trans_le hB1
  have hBUpper : B ≤ 3*x^3 := by
    calc
      _ ≤ x^2*(3*x) := mul_le_mul
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hQn' 2) (by linarith) (by positivity) (by positivity)
      _ = _ := by ring
  have hBLog : Real.log B ≤ 4*Real.log x := by
    calc
      _ ≤ Real.log (3*x^3) := Real.log_le_log hB0 hBUpper
      _ = Real.log 3 + 3*Real.log x := by
        rw [Real.log_mul (by norm_num : (3:ℝ) ≠ 0) (by positivity), Real.log_pow]
        norm_num
      _ ≤ _ := by
        have hLog3 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
        change 50 ≤ Real.log x at hLog
        linarith only [hLog3,hLog]
  have hExponent : Real.log B*(s*g) ≤ 12000*Real.log (Real.log x) := by
    calc
      _ ≤ (4*Real.log x)*(s*g) := mul_le_mul_of_nonneg_right hBLog (mul_nonneg hs hg)
      _ = (3720*s)*Real.log (Real.log x) := by
        dsimp only [g,PacketFixedWindowMoment.gap]
        field_simp [hLog0.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp only [s]; norm_num) hLogLog
  have hBPow : B^(min 1 (s*g)) ≤ L^12000 := by
    calc
      _ ≤ B^(s*g) := Real.rpow_le_rpow_of_exponent_le hB1 (min_le_right _ _)
      _ = Real.exp (Real.log B*(s*g)) := Real.rpow_def_of_pos hB0 _
      _ ≤ Real.exp (12000*Real.log (Real.log x)) := Real.exp_le_exp.mpr hExponent
      _ = (Real.log x)^12000 := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hLog0]
        norm_num [mul_comm]
      _ ≤ _ := by
        apply pow_le_pow_left₀ hLog0.le
        change Real.log x ≤ 1+Real.log x
        linarith
  have hTUpper : 2*x ≤ 64*x^3 := by
    calc
      _ ≤ 2*x^3 := mul_le_mul_of_nonneg_left (le_self_pow₀ hx (by decide)) (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hLogScale : 1+Real.log ((Q:ℝ)*(2*x)) ≤ 7*L :=
    PacketFixedWindowMoment.log_ordinate_scale_le hx hQr hQn' (by linarith) hTUpper
  have hLogScale0 : 0 ≤ 1+Real.log ((Q:ℝ)*(2*x)) := by
    have hp : 1 ≤ (Q:ℝ)*(2*x) := one_le_mul_of_one_le_of_one_le hQr (by linarith)
    linarith [Real.log_nonneg hp]
  have hRaw := hCount Q hQ (σ := 1-g) (T := 2*x) hT (by linarith [hGap])
    (by linarith only [hg]) F hF (primitiveNear n)
    (fun χ _ i hi => ((V1 χ).V2r (2*x) i).mpr (mem_primitiveNear.mp hi).2.2)
    (fun χ _ i hi => (mem_primitiveNear.mp hi).2.1.le)
  change (∑ χ ∈ F, ((primitiveNear n χ).card : ℝ)) ≤
    C*B^(min 1 (s*(1-(1-g))))*(1+Real.log ((Q:ℝ)*(2*x)))^13 at hRaw
  rw [sub_sub_cancel] at hRaw
  calc
    _ ≤ _ := hRaw
    _ ≤ C*L^12000*(7*L)^13 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hBPow (by linarith))
        (pow_le_pow_left₀ hLogScale0 hLogScale 13) (by positivity) (by positivity)
    _ = C*7^13*(L^12000*L^13) := by rw [mul_pow]; ring
    _ = _ := by rw [← pow_add]

end PacketPrimitiveWindowBand
end
end
end

section
section

open Finset MeasureTheory
open scoped BigOperators Interval

noncomputable section
namespace PacketClippedFixedWindow

/- Each clipped moving window is itself an integer interval. -/
set_option maxHeartbeats 2500000 in
theorem clippedWindow_eq_Ioc (M n h m : ℕ) :
    clippedWindow M n h m = Ioc (max M (m-h)) (min n m) := by
  ext k
  simp only [clippedWindow, mem_filter, mem_Icc, mem_Ioc, max_lt_iff, le_min_iff]
  omega

set_option maxHeartbeats 2500000 in
theorem clippedWindow_length_le (M n h m : ℕ) :
    min n m - max M (m-h) ≤ h := by
  simpa only [clippedWindow_eq_Ioc, Nat.card_Ioc] using clippedWindow_card_le M n h m

/- Raw squared short-window sums at the two endpoints of the coefficient support. -/
set_option maxHeartbeats 2500000 in
def clippedEndpointEnergy (M n h : ℕ) (b : ℕ → ℂ) : ℝ :=
  (∑ m ∈ Ico (M+1) (M+h), ‖∑ k ∈ clippedWindow M n h m, b k‖^2) +
    (∑ m ∈ Ico n (n+h), ‖∑ k ∈ clippedWindow M n h m, b k‖^2)

/- Split the discrete moving energy into complete interior windows and raw endpoint energy. -/
set_option maxHeartbeats 2500000 in
theorem clipped_moving_energy_eq_window_endpoint {M n h : ℕ} (hh : 0 < h)
    (hMn : M + h ≤ n) (b : ℕ → ℂ) :
    (∑ m ∈ range (n + 1 + h),
        ‖GoldbachWindow.moving (n + 1) h (clippedPrefix M n b) m‖^2) =
      (∑ y ∈ Ico M (n - h), ‖∑ k ∈ Ioc y (y + h), b k‖^2) +
        clippedEndpointEnergy M n h b := by
  let energy (m : ℕ) := ‖GoldbachWindow.moving (n + 1) h (clippedPrefix M n b) m‖^2
  have hSplit :
      (∑ m ∈ range (n + 1 + h), energy m) =
        (∑ m ∈ Ico 0 (M + 1), energy m) +
        (∑ m ∈ Ico (M + 1) (M + h), energy m) +
        (∑ m ∈ Ico (M + h) n, energy m) +
        (∑ m ∈ Ico n (n + h), energy m) +
        (∑ m ∈ Ico (n + h) (n + 1 + h), energy m) := by
    rw [Finset.sum_Ico_consecutive energy (by omega : 0 ≤ M + 1)
          (by omega : M + 1 ≤ M + h),
        Finset.sum_Ico_consecutive energy (by omega : 0 ≤ M + h) hMn,
        Finset.sum_Ico_consecutive energy (by omega : 0 ≤ n) (by omega : n ≤ n + h),
        Finset.sum_Ico_consecutive energy (by omega : 0 ≤ n + h)
          (by omega : n + h ≤ n + 1 + h), Nat.Ico_zero_eq_range]
  have hFirst : (∑ m ∈ Ico 0 (M + 1), energy m) = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    have hm' := (mem_Ico.mp hm).2
    simp only [energy, moving_clipped_eq_zero (Or.inl (by omega : m ≤ M)), norm_zero, zero_pow
      (by decide : 2 ≠ 0)]
  have hLast : (∑ m ∈ Ico (n + h) (n + 1 + h), energy m) = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    simp only [energy, moving_clipped_eq_zero (Or.inr (mem_Ico.mp hm).1), norm_zero,
      zero_pow (by decide : 2 ≠ 0)]
  have hMiddle :
      (∑ m ∈ Ico (M + h) n, energy m) =
        ∑ y ∈ Ico M (n - h), ‖∑ k ∈ Ioc y (y + h), b k‖^2 := by
    have hShift : n - h + h = n := by omega
    have hTranslate := Finset.sum_Ico_add' energy M (n - h) h
    rw [hShift] at hTranslate
    calc
      _ = ∑ y ∈ Ico M (n - h), energy (y + h) := hTranslate.symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro y hy
        have hy' := mem_Ico.mp hy
        simp only [energy, moving_clipped_of_interior hy'.1 (by omega : y + h ≤ n)]
  change (∑ m ∈ range (n + 1 + h), energy m) = _
  rw [hSplit, hFirst, hLast, hMiddle, zero_add, add_zero]
  unfold clippedEndpointEnergy
  simp_rw [← moving_clipped_eq_sum]
  change (∑ m ∈ Ico (M+1) (M+h), energy m) +
      (∑ y ∈ Ico M (n-h), ‖∑ k ∈ Ioc y (y+h), b k‖^2) +
      (∑ m ∈ Ico n (n+h), energy m) = _
  ring

/- Fourier energy after clipping with the exact endpoint window sum. -/
set_option maxHeartbeats 2500000 in
theorem clipped_fourier_le_window_endpoint {M n h : ℕ} (hh : 0 < h) (hMn : M+h ≤ n)
    (r : ℝ) (hr : 0 ≤ r) (hRadius : 6 * (h : ℝ) * r ≤ 1) (b : ℕ → ℂ) :
    (h : ℝ)^2 / 4 *
        (∫ t in (-r)..r, ‖GoldbachWindow.poly (n + 1) (clippedPrefix M n b) t‖^2) ≤
      (∫ y in (M : ℝ)..((n - h : ℕ) : ℝ), ‖shortWindow h b y‖^2) +
        clippedEndpointEnergy M n h b := by
  have hEnergy := GoldbachWindow.low_frequency_le (n+1) h (clippedPrefix M n b) r hh hr hRadius
  rw [clipped_moving_energy_eq_window_endpoint hh hMn b] at hEnergy
  exact hEnergy.trans_eq (congrArg (fun x : ℝ => x + clippedEndpointEnergy M n h b)
    (V2h.V8z (fun y => ‖∑ k ∈ Ioc y (y + h), b k‖^2) (by omega : M ≤ n-h)))

/- Add the bounded near modes to the raw endpoint energy budget. -/
set_option maxHeartbeats 2500000 in
theorem clippedEndpointEnergy_add_smoothed_le {ι : Type*} {M n h : ℕ}
    (d : ℝ) (hd : 0 < d) (hM : 1+d ≤ (M : ℝ))
    (S : Finset ι) (ρ : ι → ℂ) (hρ₀ : ∀ i ∈ S, 0 < (ρ i).re)
    (hρ₁ : ∀ i ∈ S, (ρ i).re ≤ 1) (b : ℕ → ℂ) :
    clippedEndpointEnergy M n h (fun m => b m + ∑ i ∈ S, smoothedMode d (ρ i) m) ≤
      2*clippedEndpointEnergy M n h b + 4*(h : ℝ)^3*(S.card : ℝ)^2 := by
  let c (m : ℕ) := ∑ i ∈ S, smoothedMode d (ρ i) m
  let copies := (S.card : ℝ)
  let window (f : ℕ → ℂ) (m : ℕ) := ∑ k ∈ clippedWindow M n h m, f k
  have hCopies : 0 ≤ copies := Nat.cast_nonneg _
  have hModeCoeff (k : ℕ) (hk : k ∈ Ioc M n) : ‖c k‖ ≤ copies := by
    have hk' : (M : ℝ) ≤ (k : ℝ)-1 := by
      have hNat : M+1 ≤ k := (mem_Ioc.mp hk).1
      have hCast : (M : ℝ)+1 ≤ k := by exact_mod_cast hNat
      linarith
    calc
      _ ≤ ∑ i ∈ S, ‖smoothedMode d (ρ i) k‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ S, (1 : ℝ) := Finset.sum_le_sum (fun i hi =>
        norm_smoothedMode_le d (ρ i) k hd (hM.trans hk') (hρ₀ i hi) (hρ₁ i hi))
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hPoint (m : ℕ) :
      ‖window (fun k => b k+c k) m‖^2 ≤ 2*‖window b m‖^2 + 2*((h : ℝ)*copies)^2 := by
    have hMode := norm_moving_clipped_le (M := M) (n := n) (h := h) c copies hCopies hModeCoeff m
    rw [moving_clipped_eq_sum] at hMode
    have hModeSq : ‖window c m‖^2 ≤ ((h : ℝ)*copies)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) hMode 2
    have hSq := V1e.V1ws (window b m) (-window c m)
    rw [sub_neg_eq_add, norm_neg] at hSq
    rw [show window (fun k => b k+c k) m = window b m+window c m by
      dsimp only [window]
      exact Finset.sum_add_distrib]
    linarith only [hSq, hModeSq]
  have hEdge (u v : ℕ) (hLen : v-u ≤ h) :
      (∑ m ∈ Ico u v, ‖window (fun k => b k+c k) m‖^2) ≤
        2*(∑ m ∈ Ico u v, ‖window b m‖^2) + 2*(h : ℝ)*((h : ℝ)*copies)^2 := by
    have hCard : ((Ico u v).card : ℝ) ≤ h := by
      exact_mod_cast ((Nat.card_Ico u v).trans_le hLen)
    calc
      _ ≤ ∑ m ∈ Ico u v, (2*‖window b m‖^2 + 2*((h : ℝ)*copies)^2) :=
        Finset.sum_le_sum (fun m _ => hPoint m)
      _ = 2*(∑ m ∈ Ico u v, ‖window b m‖^2) + ((Ico u v).card : ℝ)*(2*((h : ℝ)*copies)^2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        have hMul := mul_le_mul_of_nonneg_right hCard (show 0 ≤ 2*((h : ℝ)*copies)^2 by positivity)
        exact add_le_add le_rfl (hMul.trans_eq (by ring))
  have hEdges := add_le_add (hEdge (M+1) (M+h) (by omega)) (hEdge n (n+h) (by omega))
  unfold clippedEndpointEnergy
  exact hEdges.trans_eq (by dsimp only [window,copies]; ring)

/- Control the Fourier energy using raw endpoint sums and the continuous
    corrected window inside the coefficient support. -/
set_option maxHeartbeats 2500000 in
theorem clipped_corrected_fourier_le_endpoint {ι : Type*} {M n h : ℕ}
    (hh : 0 < h) (hMn : M+h ≤ n) (d r : ℝ) (hd : 0 < d) (hM : 1+d ≤ (M : ℝ))
    (hr : 0 ≤ r) (hRadius : 6 * (h : ℝ) * r ≤ 1)
    (S : Finset ι) (ρ : ι → ℂ) (hρ₀ : ∀ i ∈ S, 0 < (ρ i).re)
    (hρ₁ : ∀ i ∈ S, (ρ i).re ≤ 1)
    (b : ℕ → ℂ) :
    (h : ℝ)^2 / 4 *
        (∫ t in (-r)..r, ‖GoldbachWindow.poly (n + 1)
          (clippedPrefix M n (fun m => b m + ∑ i ∈ S, smoothedMode d (ρ i) m)) t‖^2) ≤
      2 * (∫ y in (M : ℝ)..((n-h : ℕ) : ℝ),
        ‖shortWindow h b y + V6i.V3q (fun u => ∑ i ∈ S, V1e.Ve u (h : ℝ) (ρ i)) d y‖^2) +
        8 * (n : ℝ) * (S.card : ℝ)^2 + 2 * clippedEndpointEnergy M n h b +
        4 * (h : ℝ)^3 * (S.card : ℝ)^2 := by
  let corrected (m : ℕ) := b m + ∑ i ∈ S, smoothedMode d (ρ i) m
  let window (y : ℝ) := shortWindow h b y + smoothedCorrection d (h : ℝ) S ρ y
  let a := (M : ℝ)
  let c := ((n-h : ℕ) : ℝ)
  let copies := (S.card : ℝ)
  have hCopies : 0 ≤ copies := Nat.cast_nonneg _
  have hacNat : M ≤ n-h := by omega
  have hac : a ≤ c := by
    change (M : ℝ) ≤ ((n-h : ℕ) : ℝ)
    exact_mod_cast hacNat
  have hcN : c ≤ (n : ℝ) := by
    change ((n-h : ℕ) : ℝ) ≤ (n : ℝ)
    exact_mod_cast Nat.sub_le n h
  have hBase := clipped_fourier_le_window_endpoint hh hMn r hr hRadius corrected
  have hInt : IntervalIntegrable (fun y => ‖window y‖^2) volume a c :=
    shortWindow_smoothed_norm_sq_integrable M (n-h) h hacNat d S ρ b hd hM hρ₀ hρ₁
  have hError (y : ℝ) (hy : y ∈ Set.Icc a c) : ‖shortWindow h corrected y - window y‖ ≤
      2*copies := by
    have hy₀ : 0 ≤ y := (Nat.cast_nonneg M).trans hy.1
    have hyNat : M ≤ ⌊y⌋₊ := Nat.le_floor (show (M : ℝ) ≤ y from hy.1)
    have hyF : (M : ℝ) ≤ ((⌊y⌋₊ : ℕ) : ℝ) := by exact_mod_cast hyNat
    have hFy : ((⌊y⌋₊ : ℕ) : ℝ) ≤ y := Nat.floor_le hy₀
    have hStep : y-((⌊y⌋₊ : ℕ) : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one y]
    have hCorr := norm_smoothedCorrection_sub_le d (h : ℝ) S ρ
      (⌊y⌋₊ : ℝ) y hd (Nat.cast_nonneg h) (hM.trans hyF) hFy hρ₀ hρ₁
    change ‖shortWindow h (fun m => b m + ∑ i ∈ S, smoothedMode d (ρ i) m) y -
      (shortWindow h b y + smoothedCorrection d (h : ℝ) S ρ y)‖ ≤ 2*copies
    rw [shortWindow_corrected_eq, add_sub_add_left_eq_sub]
    exact hCorr.trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hStep
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hCopies))
  have hPoint (y : ℝ) (hy : y ∈ Set.Icc a c) :
      ‖shortWindow h corrected y‖^2 ≤ 2*‖window y‖^2 + 8*copies^2 := by
    have h := V1e.V1ws (shortWindow h corrected y - window y) (-window y)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at h
    have hSq := pow_le_pow_left₀ (norm_nonneg _) (hError y hy) 2
    nlinarith only [h, hSq]
  have hIntegral : (∫ y in a..c, ‖shortWindow h corrected y‖^2) ≤
      2 * (∫ y in a..c, ‖window y‖^2) + 8 * (n : ℝ) * copies^2 := by
    have hCmp := intervalIntegral.integral_mono_on hac
      (shortWindow_norm_sq_intervalIntegrable M (n-h) h hacNat corrected)
      ((hInt.const_mul 2).add intervalIntegrable_const) hPoint
    rw [intervalIntegral.integral_add (hInt.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hCmp
    have hLen : c-a ≤ n := by dsimp only [a]; linarith [Nat.cast_nonneg (α := ℝ) M]
    calc
      _ ≤ _ := hCmp
      _ ≤ _ := by
        have hTerm := mul_le_mul_of_nonneg_right hLen (by positivity : 0 ≤ 8*copies^2)
        linarith only [hTerm]
  have hExplicit : (∫ y in a..c, ‖window y‖^2) =
      ∫ y in a..c,
        ‖shortWindow h b y + V6i.V3q (fun u => ∑ i ∈ S, V1e.Ve u (h : ℝ) (ρ i)) d y‖^2 := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le hac] at hy
    dsimp only [window]
    exact congrArg (fun z : ℂ => ‖shortWindow h b y + z‖^2)
      (smoothedCorrection_eq_explicit d (h : ℝ) S ρ y hd (by linarith [hy.1])
        (Nat.cast_nonneg h))
  rw [hExplicit] at hIntegral
  have hEdges := clippedEndpointEnergy_add_smoothed_le (n := n) (h := h)
    d hd hM S ρ hρ₀ hρ₁ b
  exact hBase.trans ((add_le_add hIntegral hEdges).trans_eq (by dsimp only [copies]; ring))


end PacketClippedFixedWindow

namespace PacketPrimitiveWindowBand

open PacketClippedFixedWindow

set_option maxHeartbeats 500000 in
/- Sum the Fourier energy over a family, given a family-level bound on the raw endpoints. -/
set_option maxHeartbeats 2500000 in
theorem corrected_fourier_sum_le_endpoint {κ ι : Type*} [DecidableEq ι]
    (F : Finset κ) (full near : κ → Finset ι) (ρ : κ → ι → ℂ)
    (b : κ → ℕ → ℂ) {M n h : ℕ} (hh : 0 < h) (hMn : M+h ≤ n)
    (d r C Efull Erest Eendpoint : ℝ) (hd : 0 < d) (hM : 1+d ≤ (M : ℝ))
    (hr : 0 ≤ r) (hRadius : 6 * (h : ℝ) * r ≤ 1)
    (hNear : ∀ f ∈ F, near f ⊆ full f)
    (hρ : ∀ f ∈ F, ∀ i ∈ full f, 0 < (ρ f i).re ∧ (ρ f i).re ≤ 1)
    (hCards : (∑ f ∈ F, ((near f).card : ℝ)) ≤ C)
    (hFull : (∑ f ∈ F, ∫ y in (M : ℝ)..((n-h : ℕ) : ℝ),
      ‖shortWindow h (b f) y + zeroWindow d h (full f) (ρ f) y‖^2) ≤ Efull)
    (hRest : (∑ f ∈ F, ∫ y in (M : ℝ)..((n-h : ℕ) : ℝ),
      ‖zeroWindow d h (full f \ near f) (ρ f) y‖^2) ≤ Erest)
    (hEndpoint : (∑ f ∈ F, clippedEndpointEnergy M n h (b f)) ≤ Eendpoint) :
    (∑ f ∈ F, ∫ t in (-r)..r, ‖correctedFourier M n d (near f) (ρ f) (b f) t‖^2) ≤
      16 * (Efull+Erest) / (h : ℝ)^2 + 32 * (n : ℝ) * C^2 / (h : ℝ)^2 +
        8 * Eendpoint / (h : ℝ)^2 + 16 * (h : ℝ) * C^2 := by
  let a := (M : ℝ)
  let c := ((n-h : ℕ) : ℝ)
  let P (f : κ) := ∫ t in (-r)..r, ‖correctedFourier M n d (near f) (ρ f) (b f) t‖^2
  let A (f : κ) (y : ℝ) := shortWindow h (b f) y + zeroWindow d h (full f) (ρ f) y
  let Z (f : κ) (y : ℝ) := zeroWindow d h (full f \ near f) (ρ f) y
  let W (f : κ) (y : ℝ) := shortWindow h (b f) y + zeroWindow d h (near f) (ρ f) y
  let S (f : κ) := ((near f).card : ℝ)
  have hNat : M ≤ n-h := by omega
  have hac : a ≤ c := by
    change (M : ℝ) ≤ ((n-h : ℕ) : ℝ)
    exact_mod_cast hNat
  have hSumW : (∑ f ∈ F, ∫ y in a..c, ‖W f y‖^2) ≤ 2*Efull+2*Erest := by
    calc
      _ ≤ ∑ f ∈ F, (2 * (∫ y in a..c, ‖A f y‖^2) + 2 * (∫ y in a..c, ‖Z f y‖^2)) := by
        apply Finset.sum_le_sum
        intro f hf
        have hAInt : IntervalIntegrable (fun y => ‖A f y‖^2) volume a c :=
          window_zero_norm_sq_integrable M (n-h) h hNat d (full f) (ρ f) (b f) hd hM
            (fun i hi => (hρ f hf i hi).1) (fun i hi => (hρ f hf i hi).2)
        have hZInt : IntervalIntegrable (fun y => ‖Z f y‖^2) volume a c :=
          window_zero_norm_sq_integrable_of_zero M (n-h) h hNat d (full f \ near f) (ρ f) hd hM
            (fun i hi => (hρ f hf i (Finset.mem_sdiff.mp hi).1).1)
            (fun i hi => (hρ f hf i (Finset.mem_sdiff.mp hi).1).2)
        have hWInt : IntervalIntegrable (fun y => ‖W f y‖^2) volume a c :=
          window_zero_norm_sq_integrable M (n-h) h hNat d (near f) (ρ f) (b f) hd hM
            (fun i hi => (hρ f hf i (hNear f hf hi)).1)
            (fun i hi => (hρ f hf i (hNear f hf hi)).2)
        have hPoint (y : ℝ) (hy : y ∈ Set.Icc a c) :
            ‖W f y‖^2 ≤ 2*‖A f y‖^2 + 2*‖Z f y‖^2 := by
          have hdy : d < y := by
            have hyM : (M : ℝ) ≤ y := hy.1
            linarith
          have hSplit := zeroWindow_split d h (full f) (near f) (hNear f hf) (ρ f) y hd hdy
          have hEq : A f y - Z f y = W f y := by
            dsimp only [A, Z, W]
            rw [hSplit]
            abel
          simpa only [hEq] using V1e.V1ws (A f y) (Z f y)
        have hcmp := intervalIntegral.integral_mono_on hac hWInt
          ((hAInt.const_mul 2).add (hZInt.const_mul 2)) hPoint
        simpa only [intervalIntegral.integral_add (hAInt.const_mul 2) (hZInt.const_mul 2),
          intervalIntegral.integral_const_mul] using hcmp
      _ = 2*(∑ f ∈ F, ∫ y in a..c, ‖A f y‖^2) + 2*(∑ f ∈ F, ∫ y in a..c, ‖Z f y‖^2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hFull (by norm_num))
        (mul_le_mul_of_nonneg_left hRest (by norm_num))
  have hSumS : (∑ f ∈ F, (S f)^2) ≤ C^2 := sum_cards_sq_le F near C hCards
  have hScaled : (h : ℝ)^2/4 * (∑ f ∈ F, P f) ≤
      4*(Efull+Erest)+8*(n : ℝ)*C^2+2*Eendpoint+4*(h : ℝ)^3*C^2 := by
    calc
      _ = ∑ f ∈ F, ((h : ℝ)^2/4 * P f) := by rw [Finset.mul_sum]
      _ ≤ ∑ f ∈ F, (2*(∫ y in a..c, ‖W f y‖^2) + 8*(n : ℝ)*(S f)^2 +
          2*clippedEndpointEnergy M n h (b f) + 4*(h : ℝ)^3*(S f)^2) := by
        apply Finset.sum_le_sum
        intro f hf
        exact clipped_corrected_fourier_le_endpoint hh hMn d r hd hM hr hRadius
          (near f) (ρ f) (fun i hi => (hρ f hf i (hNear f hf hi)).1)
          (fun i hi => (hρ f hf i (hNear f hf hi)).2) (b f)
      _ = 2*(∑ f ∈ F, ∫ y in a..c, ‖W f y‖^2) + 8*(n : ℝ)*(∑ f ∈ F, (S f)^2) +
          2*(∑ f ∈ F, clippedEndpointEnergy M n h (b f)) + 4*(h : ℝ)^3*(∑ f ∈ F, (S f)^2) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ 2*(2*Efull+2*Erest)+8*(n : ℝ)*C^2+2*Eendpoint+4*(h : ℝ)^3*C^2 := by
        exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hSumW (by norm_num))
          (mul_le_mul_of_nonneg_left hSumS (by positivity)))
          (mul_le_mul_of_nonneg_left hEndpoint (by norm_num)))
          (mul_le_mul_of_nonneg_left hSumS (by positivity))
      _ = _ := by ring
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  apply le_of_mul_le_mul_left _ (show 0 < (h : ℝ)^2/4 by positivity)
  refine hScaled.trans_eq ?_
  field_simp [hhR.ne'] <;> ring


end PacketPrimitiveWindowBand
end
end
end

section
section

open Finset OAI.Ostmann
open scoped BigOperators Classical

namespace PacketLargeSieveWindow

open PacketFixedWindowCount PacketClippedFixedWindow

set_option maxHeartbeats 2500000 in
theorem character_interval_energy_le (Q first length : ℕ) (a : ℕ → ℂ) :
    (∑ χ ∈ primitiveCharacterFamily Q,
      ‖∑ k ∈ Ico first (first + length), a k * χ.character (k : ZMod χ.modulus)‖^2) ≤
      ((length : ℝ) + (Q : ℝ)^2) * ∑ k ∈ Ico first (first + length), ‖a k‖^2 := by
  classical
  let e (r : ℕ) (ψ : DirichletCharacter ℂ r) : ℝ :=
    ‖∑ k ∈ Ico first (first + length), a k * ψ (k : ZMod r)‖^2
  change (∑ χ ∈ primitiveCharacterFamily Q, e χ.modulus χ.character) ≤ _
  rw [sum_primitiveCharacterFamily Q e]
  refine (sum_le_sum ?_).trans (SharpMultiplicativeInterval.sharp first length Q a)
  intro r hr
  let prim := (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive)
  let nonprincipal := (univ : Finset (DirichletCharacter ℂ r)).filter
    (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1)
  have hSub : nonprincipal ⊆ prim := by
    intro ψ hψ
    exact mem_filter.mpr ⟨mem_univ ψ, (mem_filter.mp hψ).2.1⟩
  have hPos : 0 < (r.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (show 0 < r from (mem_Icc.mp hr).1)
  have hφ : (r.totient : ℝ) ≤ r := by exact_mod_cast Nat.totient_le r
  have hRatio : 1 ≤ (r : ℝ) / (r.totient : ℝ) := (one_le_div hPos).2 hφ
  have hEnergy : 0 ≤ ∑ ψ ∈ prim, e r ψ := sum_nonneg (fun _ _ => sq_nonneg _)
  calc
    _ ≤ ∑ ψ ∈ prim, e r ψ :=
      sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := le_mul_of_one_le_left hEnergy hRatio

set_option maxHeartbeats 2500000 in
theorem clipped_character_window_energy_le (Q M n h m : ℕ) (B : ℝ)
    (hB : 0 ≤ B) (hb : ∀ k ∈ Ioc M n, ‖(ArithmeticFunction.vonMangoldt k : ℂ)‖ ≤ B) :
    (∑ χ ∈ primitiveCharacterFamily Q, ‖∑ k ∈ clippedWindow M n h m, Vl χ k‖^2) ≤
      ((h : ℝ)+(Q : ℝ)^2) * ((h : ℝ)*B^2) := by
  classical
  let first := m+1-h
  let J := clippedWindow M n h m
  let a (k : ℕ) : ℂ := if k ∈ J then (ArithmeticFunction.vonMangoldt k : ℂ) else 0
  have hSub : J ⊆ Ico first (first+h) := by
    intro k hk
    simp only [J, clippedWindow, mem_filter, mem_Icc] at hk
    exact mem_Ico.mpr ⟨hk.1.1, by dsimp only [first]; omega⟩
  have hSet : (Ico first (first+h)).filter (fun k => k ∈ J) = J := by
    ext k
    simp only [mem_filter]
    exact ⟨And.right, fun hk => ⟨hSub hk,hk⟩⟩
  have hSum (χ : PrimitiveComplexCharacter) :
      (∑ k ∈ Ico first (first+h), a k * χ.character (k : ZMod χ.modulus)) =
        ∑ k ∈ J, Vl χ k := by
    simp only [a, ite_mul, zero_mul, ← Finset.sum_filter, hSet, Vl, mul_comm]
  have hBsq : (∑ k ∈ Ico first (first+h), ‖a k‖^2) ≤ (h : ℝ)*B^2 := by
    calc
      _ ≤ ∑ _k ∈ Ico first (first+h), B^2 := by
        apply sum_le_sum
        intro k _
        by_cases hk : k ∈ J
        · have hEnd : k ∈ Ioc M n := mem_Ioc.mpr (mem_filter.mp hk).2
          simp only [a, ite_eq_left hk]
          exact pow_le_pow_left₀ (norm_nonneg _) (hb k hEnd) 2
        · simp only [a, ite_eq_right hk, norm_zero, zero_pow (by decide : 2 ≠ 0)]
          exact sq_nonneg _
      _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.add_sub_cancel_left]
  calc
    _ = ∑ χ ∈ primitiveCharacterFamily Q,
        ‖∑ k ∈ Ico first (first+h), a k * χ.character (k : ZMod χ.modulus)‖^2 := by
      exact (sum_congr rfl (fun χ _ => congrArg (fun z : ℂ => ‖z‖^2) (hSum χ))).symm
    _ ≤ ((h : ℝ)+(Q : ℝ)^2) * ∑ k ∈ Ico first (first+h), ‖a k‖^2 :=
      character_interval_energy_le Q first h a
    _ ≤ _ := mul_le_mul_of_nonneg_left hBsq (by positivity)

set_option maxHeartbeats 2500000 in
theorem clipped_endpoint_character_energy_le (Q M n h : ℕ) (B : ℝ)
    (hB : 0 ≤ B) (hb : ∀ k ∈ Ioc M n, ‖(ArithmeticFunction.vonMangoldt k : ℂ)‖ ≤ B) :
    (∑ χ ∈ primitiveCharacterFamily Q, clippedEndpointEnergy M n h (Vl χ)) ≤
      2*(h : ℝ)^2*((h : ℝ)+(Q : ℝ)^2)*B^2 := by
  classical
  let K := ((h : ℝ)+(Q : ℝ)^2)*((h : ℝ)*B^2)
  let G (χ : PrimitiveComplexCharacter) (m : ℕ) :=
    ‖∑ k ∈ clippedWindow M n h m, Vl χ k‖^2
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hEdge (u v : ℕ) (hLen : v - u ≤ h) :
      (∑ χ ∈ primitiveCharacterFamily Q, ∑ m ∈ Ico u v, G χ m) ≤ (h : ℝ)*K := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _m ∈ Ico u v, K := sum_le_sum (fun m _ =>
        clipped_character_window_energy_le Q M n h m B hB hb)
      _ = ((v-u : ℕ) : ℝ)*K := by rw [sum_const, nsmul_eq_mul, Nat.card_Ico]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hLen) hK
  change (∑ χ ∈ primitiveCharacterFamily Q, ((∑ m ∈ Ico (M+1) (M+h), G χ m) +
    (∑ m ∈ Ico n (n+h), G χ m))) ≤ _
  rw [sum_add_distrib]
  calc
    _ ≤ (h : ℝ)*K + (h : ℝ)*K := by
      exact add_le_add (hEdge (M+1) (M+h) (by omega)) (hEdge n (n+h) (by omega))
    _ = _ := by dsimp only [K]; ring

end PacketLargeSieveWindow

end
end

section
open Filter Finset MeasureTheory OAI.Ostmann
open scoped BigOperators Interval Topology

noncomputable section
namespace PacketPrimitiveWindowBand
open PacketClippedFixedWindow

set_option maxHeartbeats 500000 in
/- The complement zero energy is an explicit input. The theorem accounts for the
    full primitive formula errors, near-mode floor errors, and both clipped ends. -/
set_option maxHeartbeats 2500000 in
theorem primitive_band_from_residual :
    ∃ D : ℝ, 0 < D ∧ ∀ (n M h Q : ℕ), 1 ≤ n → 0 < h → M+h ≤ n →
      1 ≤ Q → (Q : ℝ)^2 ≤ 8*(n : ℝ) → 4 ≤ M → h ≤ M → Q ≤ M →
      1+smoothingLength n ≤ (M : ℝ) → smoothingLength n ≤ (M : ℝ)/2 →
      ∀ (r C Erest : ℝ), 0 ≤ r → 6*(h : ℝ)*r ≤ 1 →
      ∀ (F : Finset PrimitiveComplexCharacter) (near : PrimitiveComplexCharacter → Finset ℕ),
      (∀ χ ∈ F, χ.modulus ≤ Q) → (F.card : ℝ) ≤ (Q : ℝ)^2 →
      (∀ χ ∈ F, near χ ⊆ primitiveZeros n χ) →
      (∑ χ ∈ F, ((near χ).card : ℝ)) ≤ C →
      (∑ χ ∈ F, ∫ y in (M : ℝ)..((n-h : ℕ) : ℝ),
        ‖zeroWindow (smoothingLength n) h (primitiveZeros n χ \ near χ) (V1 χ).zeros y‖^2)
        ≤ Erest →
      (∑ χ ∈ F, ∫ t in (-r)..r,
        ‖correctedFourier M n (smoothingLength n) (near χ) (V1 χ).zeros (Vl χ) t‖^2) ≤
        16*Erest/(h : ℝ)^2 +
          D*(n : ℝ)*(Q : ℝ)^2*(smoothingLength n)^2*(logScale n)^2/(h : ℝ)^2 +
          32*(n : ℝ)*C^2/(h : ℝ)^2 + 16*((h : ℝ)+(Q : ℝ)^2)*(logScale n)^2 + 16*(h : ℝ)*C^2 := by
  obtain ⟨D,hD,hPoint⟩ := primitive_formula_uniform
  refine ⟨16*D^2,by positivity,?_⟩
  intro n M h Q hn hh hMn hQ hQsq hM4 hhM hQM hM hdM r C Erest hr hRadius
    F near hConductor hFamily hNear hCount hRest
  let d := smoothingLength n
  let L := logScale n
  let a := (M : ℝ)
  let c := ((n-h : ℕ) : ℝ)
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < d := Real.rpow_pos_of_pos (zero_lt_one.trans_le hnR) _
  have hL : 0 ≤ L := by dsimp only [L,logScale]; linarith [Real.log_nonneg hnR]
  have hNat : M ≤ n-h := by omega
  have hac : a ≤ c := by
    change (M : ℝ) ≤ ((n-h : ℕ) : ℝ)
    exact_mod_cast hNat
  have hcN : c ≤ n := by
    change ((n-h : ℕ) : ℝ) ≤ (n : ℝ)
    exact_mod_cast Nat.sub_le n h
  have ha0 : 0 ≤ a := Nat.cast_nonneg _
  have hρ (χ : PrimitiveComplexCharacter) (_hχ : χ ∈ F) (i : ℕ) (_hi : i ∈ primitiveZeros n χ) :
    0 < ((V1 χ).zeros i).re ∧ ((V1 χ).zeros i).re ≤ 1 :=
    ⟨((V1 χ).in_strip i).1, ((V1 χ).in_strip i).2.le⟩
  have hIntegral (χ : PrimitiveComplexCharacter) (hχ : χ ∈ F) :
      (∫ y in a..c, ‖shortWindow h (Vl χ) y +
          zeroWindow d h (primitiveZeros n χ) (V1 χ).zeros y‖^2) ≤ (n : ℝ)*(D*d*L)^2 := by
    have hInt := window_zero_norm_sq_integrable M (n-h) h hNat d (primitiveZeros n χ)
      (V1 χ).zeros (Vl χ) hd hM (fun i hi => (hρ χ hχ i hi).1) (fun i hi => (hρ χ hχ i hi).2)
    have hNorm (y : ℝ) (hy : y ∈ Set.Icc a c) :
        ‖shortWindow h (Vl χ) y +
          zeroWindow d h (primitiveZeros n χ) (V1 χ).zeros y‖ ≤ D*d*L := by
      have hyM : (M : ℝ) ≤ y := hy.1
      have hM4' : (4:ℝ) ≤ M := by exact_mod_cast hM4
      have hhM' : (h:ℝ) ≤ M := by exact_mod_cast hhM
      have hQM' : (Q:ℝ) ≤ M := by exact_mod_cast hQM
      exact hPoint hn hQ hQsq (hM4'.trans hyM) (hy.2.trans hcN)
        (hhM'.trans hyM) (hQM'.trans hyM) (hdM.trans (by linarith)) χ (hConductor χ hχ)
    calc
      _ ≤ ∫ _y in a..c, (D*d*L)^2 :=
        intervalIntegral.integral_mono_on hac hInt intervalIntegrable_const
          (fun y hy => pow_le_pow_left₀ (norm_nonneg _) (hNorm y hy) 2)
      _ = (c-a)*(D*d*L)^2 := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hcN,ha0]) (sq_nonneg _)
  have hFull : (∑ χ ∈ F, ∫ y in a..c, ‖shortWindow h (Vl χ) y +
      zeroWindow d h (primitiveZeros n χ) (V1 χ).zeros y‖^2) ≤
      (Q:ℝ)^2 * ((n:ℝ)*(D*d*L)^2) := by
    calc
      _ ≤ ∑ _χ ∈ F, (n:ℝ)*(D*d*L)^2 := Finset.sum_le_sum hIntegral
      _ = (F.card : ℝ)*((n:ℝ)*(D*d*L)^2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hFamily (by positivity)
  let Eendpoint := 2*(h : ℝ)^2*((h : ℝ)+(Q : ℝ)^2)*L^2
  have hCoeff (k : ℕ) (hk : k ∈ Ioc M n) :
      ‖(ArithmeticFunction.vonMangoldt k : ℂ)‖ ≤ L := by
    have hkPos : 0 < k := (Nat.zero_le M).trans_lt (Finset.mem_Ioc.mp hk).1
    have hkN : (k : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Ioc.mp hk).2
    have hkLog := Real.log_le_log (by exact_mod_cast hkPos : (0:ℝ)<k) hkN
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    dsimp only [L,logScale]
    linarith only [ArithmeticFunction.vonMangoldt_le_log (n := k), hkLog]
  have hSubset : F ⊆ PacketFixedWindowCount.primitiveCharacterFamily Q :=
    fun χ hχ => PacketFixedWindowCount.mem_primitiveCharacterFamily.mpr (hConductor χ hχ)
  have hEnds : (∑ χ ∈ F, clippedEndpointEnergy M n h (Vl χ)) ≤ Eendpoint :=
    (sum_le_sum_of_subset_of_nonneg hSubset (fun χ _ _ => by unfold clippedEndpointEnergy; positivity)).trans
      (PacketLargeSieveWindow.clipped_endpoint_character_energy_le Q M n h L hL hCoeff)
  have hGeneral := corrected_fourier_sum_le_endpoint F (primitiveZeros n) near
    (fun χ => (V1 χ).zeros) Vl hh hMn d r C ((Q:ℝ)^2*((n:ℝ)*(D*d*L)^2))
    Erest Eendpoint hd hM hr hRadius hNear hρ hCount hFull hRest hEnds
  refine hGeneral.trans_eq ?_
  dsimp only [Eendpoint]
  have hhR : (h : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hh)
  field_simp [hhR] <;> ring

/- All polynomial terms in the per-band budget absorb arbitrary fixed powers
    of the logarithm. C counts only the near zero copies over the family. -/
set_option maxHeartbeats 2500000 in
theorem primitive_remainder_ledger_le {n : ℕ} (hn : 1 ≤ n) (A : ℕ)
    (Q h D C N R Erest : ℝ) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hNear : C ≤ N*(logScale n)^A)
    (hMin : (n : ℝ)^(7/20 : ℝ) ≤ h)
    (hBand : (n : ℝ)^(1/5 : ℝ)*Q^2 ≤ h)
    (hUpper : h ≤ 2*(n : ℝ)^(4/5 : ℝ))
    (hQUpper : Q^2 ≤ (n : ℝ)^(3/5 : ℝ))
    (hResidual : Erest ≤ R*h^2*(n : ℝ)/(logScale n)^10)
    (hAbsFormula : (logScale n)^12 ≤ (n : ℝ)^(1/20 : ℝ))
    (hAbsNear : (logScale n)^(2*A+10) ≤ (n : ℝ)^(1/20 : ℝ)) :
    16*Erest/h^2 + D*(n : ℝ)*Q^2*(smoothingLength n)^2*(logScale n)^2/h^2 +
      32*(n : ℝ)*C^2/h^2 + 16*(h+Q^2)*(logScale n)^2 + 16*h*C^2 ≤
        (16*R + D + 48 + 64*N^2)*(n : ℝ)/(logScale n)^10 := by
  let x := (n:ℝ)
  let L := logScale n
  have hx : 1 ≤ x := by dsimp only [x]; exact_mod_cast hn
  have hx0 := zero_lt_one.trans_le hx
  have hL : 0 < L := by dsimp only [L,logScale]; linarith [Real.log_nonneg hx]
  have hh := (Real.rpow_pos_of_pos hx0 (7/20 : ℝ)).trans_le hMin
  have hPformula := power_times_log_le_budget hn 2 hAbsFormula
  have hPnear := power_times_log_le_budget hn (2*A) hAbsNear
  have hC2 : C^2 ≤ N^2*L^(2*A) := by
    calc
      _ ≤ (N*L^A)^2 := pow_le_pow_left₀ hC hNear 2
      _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_comm A 2]
  have hScale := PacketFixedWindowGeometry.squared_error_scale_le hx hMin hBand
  have hFormula : D*x*Q^2*(smoothingLength n)^2*L^2/h^2 ≤ D*(x/L^10) := by
    rw [smoothingLength_sq, Real.sqrt_eq_rpow]
    calc
      _ = D * (x * (Q^2*x^(1/2 : ℝ)/h^2) * L^2) := by ring
      _ ≤ D * (x * x^(-(1/20 : ℝ)) * L^2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hScale hx0.le) (sq_nonneg L)) hD
      _ = D*(x^(19/20 : ℝ)*L^2) := by
        have hPow : x*x^(-(1/20 : ℝ)) = x^(19/20 : ℝ) := calc
          _ = x^(1:ℝ)*x^(-(1/20 : ℝ)) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hx0]; norm_num
        rw [hPow]
      _ ≤ _ := mul_le_mul_of_nonneg_left hPformula hD
  have hFloorScale : x/h^2 ≤ x^(3/10 : ℝ) := by
    have hH2 : x^(7/10 : ℝ) ≤ h^2 := by
      calc
        _ = (x^(7/20 : ℝ))^2 := by rw [← Real.rpow_mul_natCast hx0.le]; norm_num
        _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hx0.le _) hMin 2
    apply (div_le_iff₀ (sq_pos_of_pos hh)).2
    calc
      _ = x^(3/10 : ℝ)*x^(7/10 : ℝ) := by
        rw [← Real.rpow_add hx0, show (3/10 : ℝ)+7/10 = 1 by norm_num, Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left hH2 (by positivity)
  have hFloor : 32*x*C^2/h^2 ≤ 32*N^2*(x/L^10) := by
    have hScale' : x/h^2 ≤ x^(19/20 : ℝ) := hFloorScale.trans
      (Real.rpow_le_rpow_of_exponent_le hx (by norm_num))
    calc
      _ = 32*((x/h^2)*C^2) := by ring
      _ ≤ 32*(x^(19/20 : ℝ)*(N^2*L^(2*A))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hScale' hC2 (sq_nonneg C) (by positivity))
          (by norm_num)
      _ = (32*N^2)*(x^(19/20 : ℝ)*L^(2*A)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hPnear (by positivity)
  have hClipped : 16*(h+Q^2)*L^2 + 16*h*C^2 ≤ (48+32*N^2)*(x/L^10) := by
    have hPower : x^(4/5 : ℝ) ≤ x^(19/20 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
    have hH' : h ≤ 2*x^(19/20 : ℝ) :=
      hUpper.trans (mul_le_mul_of_nonneg_left hPower (by norm_num))
    have hQ' : Q^2 ≤ x^(19/20 : ℝ) :=
      hQUpper.trans (Real.rpow_le_rpow_of_exponent_le hx (by norm_num))
    have hHQS : h+Q^2 ≤ 3*x^(19/20 : ℝ) := by linarith only [hH',hQ']
    calc
      _ ≤ 16*(3*x^(19/20 : ℝ)*L^2) + 16*(2*x^(19/20 : ℝ)*(N^2*L^(2*A))) := by
        rw [mul_assoc 16 (h+Q^2), mul_assoc 16 h]
        exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hHQS (sq_nonneg L))
          (by norm_num)) (mul_le_mul_of_nonneg_left (mul_le_mul hH' hC2 (sq_nonneg C)
          (by positivity)) (by norm_num))
      _ = 48*(x^(19/20 : ℝ)*L^2) + (32*N^2)*(x^(19/20 : ℝ)*L^(2*A)) := by ring
      _ ≤ 48*(x/L^10)+(32*N^2)*(x/L^10) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hPformula (by norm_num))
          (mul_le_mul_of_nonneg_left hPnear (by positivity))
      _ = _ := by ring
  have hRes : 16*Erest/h^2 ≤ 16*R*(x/L^10) := by
    apply (div_le_iff₀ (sq_pos_of_pos hh)).2
    calc
      _ ≤ 16*(R*h^2*x/L^10) := mul_le_mul_of_nonneg_left hResidual (by norm_num)
      _ = _ := by ring
  calc
    _ = (16*Erest/h^2 + D*x*Q^2*(smoothingLength n)^2*L^2/h^2 + 32*x*C^2/h^2) +
        (16*(h+Q^2)*L^2 + 16*h*C^2) := by dsimp only [x,L]; ring
    _ ≤ 16*R*(x/L^10)+D*(x/L^10)+32*N^2*(x/L^10)+(48+32*N^2)*(x/L^10) := by
      exact add_le_add (add_le_add (add_le_add hRes hFormula) hFloor) hClipped
    _ = _ := by ring

set_option maxHeartbeats 600000 in
/- Uniform one-band residual energy under the analytic complement zero-window
    bound. All geometric parameters can vary with the denominator band. -/
set_option maxHeartbeats 2500000 in
theorem eventually_primitive_band_energy (R : ℝ) (hR : 0 ≤ R) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (M h Q : ℕ), 0 < h → M+h ≤ n → 1 ≤ Q →
      4 ≤ M → h ≤ M → Q ≤ M → 1+smoothingLength n ≤ (M:ℝ) →
      smoothingLength n ≤ (M:ℝ)/2 →
      (n:ℝ)^(7/20:ℝ) ≤ (h:ℝ) → (n:ℝ)^(1/5:ℝ)*(Q:ℝ)^2 ≤ (h:ℝ) →
      (h:ℝ) ≤ 2*(n:ℝ)^(4/5:ℝ) → (Q:ℝ)^2 ≤ (n:ℝ)^(3/5:ℝ) →
      ∀ r : ℝ, 0 ≤ r → 6*(h:ℝ)*r ≤ 1 →
      ∀ F : Finset PrimitiveComplexCharacter, (∀ χ ∈ F, χ.modulus ≤ Q) →
      (∑ χ ∈ F, ∫ y in (M : ℝ)..((n-h : ℕ) : ℝ),
        ‖zeroWindow (smoothingLength n) h (primitiveZeros n χ \ primitiveNear n χ)
          (V1 χ).zeros y‖^2) ≤ R*(h:ℝ)^2*(n:ℝ)/(logScale n)^10 →
      (∑ χ ∈ F, ∫ t in (-r)..r,
        ‖correctedFourier M n (smoothingLength n) (primitiveNear n χ) (V1 χ).zeros (Vl χ) t‖^2) ≤
        D*(n:ℝ)/(logScale n)^10 := by
  obtain ⟨A,hA,hGeneral⟩ := primitive_band_from_residual
  obtain ⟨N,hN,hNear⟩ := eventually_primitive_near_count
  refine ⟨16*R+A+48+64*N^2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),hNear,eventually_logScale_pow_le_twentieth 12,
    eventually_logScale_pow_le_twentieth (2*12013+10)] with n hn hNear hAbsFormula hAbsNear
  intro M h Q hh hMn hQ hM4 hhM hQM hM hdM hMin hBand hUpper hQUpper
    r hr hRadius F hConductor hRest
  let C := N*(logScale n)^12013
  let E := R*(h:ℝ)^2*(n:ℝ)/(logScale n)^10
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hQn : Q ≤ n := hQM.trans (by omega)
  have hQsq : (Q:ℝ)^2 ≤ 8*(n:ℝ) := by
    have hp : (n:ℝ)^(3/5:ℝ) ≤ n := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hnR (by norm_num : (3/5:ℝ) ≤ 1)
    exact (hQUpper.trans hp).trans
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hFamily : (F.card:ℝ) ≤ (Q:ℝ)^2 := by exact_mod_cast primitive_family_card_le Q F hConductor
  have hNear' : (∑ χ ∈ F, ((primitiveNear n χ).card : ℝ)) ≤ C :=
    hNear Q hQ hQn F hConductor
  have hC : 0 ≤ C := by
    have hL : 0 ≤ logScale n := by unfold logScale; linarith [Real.log_nonneg hnR]
    exact mul_nonneg hN.le (pow_nonneg hL _)
  have hEnergy := hGeneral n M h Q hn hh hMn hQ hQsq hM4 hhM hQM hM hdM r C E hr hRadius
    F (primitiveNear n) hConductor hFamily (fun χ _ => primitiveNear_subset n χ) hNear' hRest
  exact hEnergy.trans (primitive_remainder_ledger_le hn 12013 (Q:ℝ) (h:ℝ) A C N R E
    hA.le hC le_rfl hMin hBand hUpper hQUpper le_rfl hAbsFormula hAbsNear)


end PacketPrimitiveWindowBand
end
end

section
section

open Finset Filter MeasureTheory OAI.Ostmann
open scoped BigOperators Interval Topology

namespace PacketPrimitiveWindowBand

open PacketClippedFixedWindow

noncomputable section

set_option maxHeartbeats 2500000 in
private def principalCoefficient (m : ℕ) : ℂ := V1n m - 1

set_option maxHeartbeats 2500000 in
private def principalZeros (n : ℕ) : Finset Vx.V1o :=
  Vx.V3b (ordinateCutoff n)

set_option maxHeartbeats 2500000 in
theorem principal_formula_uniform :
    ∃ D : ℝ, 0 < D ∧ ∀ {n h : ℕ} {y : ℝ}, 1 ≤ n → 4 ≤ y → y ≤ (n : ℝ) →
      (h : ℝ) ≤ y → smoothingLength n ≤ y / 2 →
      ‖shortWindow h principalCoefficient y +
        zeroWindow (smoothingLength n) h (principalZeros n) (fun i => i.val.1) y‖ ≤
        D * smoothingLength n * logScale n := by
  obtain ⟨D, hD, hFormula⟩ := V86.V10s
  refine ⟨10 * D, by positivity, ?_⟩
  intro n h y hn hy hyN hhY hdY
  let d := smoothingLength n
  let U := ordinateCutoff n
  let L := logScale n
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hnR
  have hnLog := Real.log_nonneg hnR
  have hy₀ : 0 < y := by linarith
  have hyLog : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  have hd₁ : 1 ≤ d := Real.one_le_rpow hnR (by norm_num)
  have hd₀ := zero_lt_one.trans_le hd₁
  have hU₂ : 2 ≤ U := by
    have hCube : (1 : ℝ) ≤ (n : ℝ)^3 := one_le_pow₀ hnR
    dsimp only [U, ordinateCutoff]
    linarith only [hCube]
  have hU₀ : 0 < U := by linarith only [hU₂]
  have hL₀ : 0 ≤ L := by dsimp only [L, logScale]; linarith only [hnLog]
  have hyLogL : Real.log y ≤ L := by
    have h := Real.log_le_log hy₀ hyN
    dsimp only [L, logScale]
    linarith only [h]
  have hULimit : U ≤ 64 * (n : ℝ)^3 := by
    dsimp only [U, ordinateCutoff]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hULogScale : 1 + Real.log U ≤ 7 * L := by
    simpa only [one_mul, L, logScale, PacketFixedWindowMoment.logScale] using
      PacketFixedWindowMoment.log_ordinate_scale_le
      (Q := 1) hnR le_rfl hnR hU₀ hULimit
  have hULog : Real.log U ≤ 7 * L := by linarith only [hULogScale]
  have hULog₀ : 0 ≤ Real.log U := Real.log_nonneg (by linarith only [hU₂])
  have hdSq : d^2 = Real.sqrt n := smoothingLength_sq n
  have hFirst : d * Real.log y ≤ d * L := mul_le_mul_of_nonneg_left hyLogL hd₀.le
  have hSecond : Real.sqrt y * Real.log y / d ≤ d * L := by
    apply (div_le_iff₀ hd₀).2
    calc
      _ ≤ Real.sqrt (n : ℝ) * L :=
        mul_le_mul (Real.sqrt_le_sqrt hyN) hyLogL hyLog (Real.sqrt_nonneg _)
      _ = _ := by rw [← hdSq]; ring
  have hTailScale : y^2 ≤ U := by
    calc
      _ ≤ (n : ℝ)^2 := pow_le_pow_left₀ hy₀.le hyN 2
      _ ≤ (n : ℝ)^3 := pow_le_pow_right₀ hnR (by decide)
      _ ≤ U := by
        dsimp only [U, ordinateCutoff]
        exact le_mul_of_one_le_left (by positivity) (by norm_num)
  have hThird : y^2 * Real.log U / (d * U) ≤ 7 * d * L := by
    apply (div_le_iff₀ (mul_pos hd₀ hU₀)).2
    calc
      _ ≤ U * (7 * L) := mul_le_mul hTailScale hULog hULog₀ hU₀.le
      _ ≤ (U * (7 * L)) * d^2 :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ hd₁)
      _ = _ := by ring
  have hRaw := hFormula y y d U h hy ⟨le_rfl, by linarith only [hy₀]⟩ hhY hd₁ hdY hU₂
  rw [show principalCoefficient = (fun m => V1n m - 1) from rfl, shortWindow_principal]
  change ‖V7e.V42 h y + V6i.V3q
    (fun u => ∑ i ∈ Vx.V3b U, V1e.Ve u (h : ℝ) i.val.1) d y‖ ≤ (10 * D) * d * L
  calc
    _ ≤ D * (d * Real.log y + Real.sqrt y * Real.log y / d +
      y^2 * Real.log U / (d * U)) := hRaw
    _ ≤ D * (d * L + d * L + 7 * d * L) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add hFirst hSecond) hThird) hD.le
    _ ≤ _ := by nlinarith only [mul_nonneg (mul_nonneg hD.le hd₀.le) hL₀]

set_option maxHeartbeats 2500000 in
theorem clipped_principal_eq_mangoldt_tail (M n : ℕ) (t : ℝ) :
    GoldbachWindow.poly (n + 1) (clippedPrefix M n principalCoefficient) t =
      PacketFixedWindowArithmetic.primitiveMangoldtTail M n 1 (1 : DirichletCharacter ℂ 1) t := by
  classical
  have hPoly : GoldbachWindow.poly (n + 1) (clippedPrefix M n principalCoefficient) t =
      ∑ k ∈ Ioc M n, principalCoefficient k * PacketFixedWindowPole.polePhase ((k : ℝ) * t) := by
    have hRange : (range (n + 1)).filter (fun k => M < k ∧ k ≤ n) = Ioc M n := by
      ext k
      simp only [mem_filter, mem_range, mem_Ioc]
      omega
    change (∑ k ∈ range (n + 1), clippedPrefix M n principalCoefficient k *
      PacketFixedWindowPole.polePhase ((k : ℝ) * t)) = _
    simp only [clippedPrefix, ite_mul, zero_mul]
    rw [← Finset.sum_filter, hRange]
  have hTwist (k : ℕ) :
      GoldbachSmoothing.twistedCoefficient (1 : DirichletCharacter ℂ 1) k = V1n k := by
    have hk : (k : ZMod 1) = 1 := Subsingleton.elim _ _
    simp only [GoldbachSmoothing.twistedCoefficient, Pi.mul_apply, hk, map_one, one_mul, V1n]
  rw [hPoly]
  simp only [principalCoefficient, sub_mul, Finset.sum_sub_distrib, one_mul,
    PacketFixedWindowArithmetic.primitiveMangoldtTail, hTwist,
    PacketFixedWindowArithmetic.principalTail, if_true, PacketFixedWindowPole.geometricTail]

set_option maxHeartbeats 700000 in
theorem eventually_principal_band_energy :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (M h : ℕ), 0 < h → M + h ≤ n → 4 ≤ M →
      (n : ℝ)^(99 / 100 : ℝ) ≤ (M : ℝ) → (h : ℝ) ≤ (M : ℝ) / 2 →
      1 + smoothingLength n ≤ (M : ℝ) → smoothingLength n ≤ (M : ℝ) / 2 →
      (n : ℝ)^(7 / 20 : ℝ) ≤ (h : ℝ) → (h : ℝ) ≤ 2 * (n : ℝ)^(4 / 5 : ℝ) →
      ∀ r : ℝ, 0 ≤ r → 6 * (h : ℝ) * r ≤ 1 →
      (∫ t in (-r)..r, ‖PacketFixedWindowArithmetic.primitiveMangoldtTail
        M n 1 (1 : DirichletCharacter ℂ 1) t‖^2) ≤ D * (n : ℝ) / (logScale n)^10 := by
  classical
  obtain ⟨A, hA, hPoint⟩ := principal_formula_uniform
  obtain ⟨R, hR, hCover⟩ := PacketFixedWindowMoment.eventually_zeta_smoothed_cover
  refine ⟨16 * R + 16 * A^2 + 48, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hCover,
    eventually_logScale_pow_le_twentieth 12, eventually_logScale_pow_le_twentieth 10] with
    n hn hCoverN hAbsFormula hAbsNear
  intro M h hh hMn hM₄ hMlo hhM hM hdM hMin hUpper r hr hRadius
  let d := smoothingLength n
  let L := logScale n
  let a := (M : ℝ)
  let c := ((n - h : ℕ) : ℝ)
  let Z := principalZeros n
  let ρ (i : Vx.V1o) := i.val.1
  let Efull := (n : ℝ) * (A * d * L)^2
  let Erest := R * (h : ℝ)^2 * (n : ℝ) / L^10
  let F : Finset Unit := {()}
  let full : Unit → Finset Vx.V1o := fun _ => Z
  let near : Unit → Finset Vx.V1o := fun _ => ∅
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn₁
  have hd : 0 < d := Real.rpow_pos_of_pos hn₀ _
  have hL : 0 ≤ L := by dsimp only [L, logScale]; linarith [Real.log_nonneg hn₁]
  have hNat : M ≤ n - h := by omega
  have hac : a ≤ c := by
    change (M : ℝ) ≤ ((n - h : ℕ) : ℝ)
    exact_mod_cast hNat
  have hcN : c ≤ n := by
    change ((n - h : ℕ) : ℝ) ≤ (n : ℝ)
    exact_mod_cast Nat.sub_le n h
  have ha₀ : 0 ≤ a := Nat.cast_nonneg M
  have hρ (i : Vx.V1o) : 0 < (ρ i).re ∧ (ρ i).re ≤ 1 :=
    ⟨i.property.1.1, i.property.1.2.1.le⟩
  have hCoeff (k : ℕ) (hk : k ∈ Ioc M n) : ‖principalCoefficient k‖ ≤ L := by
    have hk₀ : 0 < k := (Nat.zero_le M).trans_lt (mem_Ioc.mp hk).1
    have hkN : (k : ℝ) ≤ n := by exact_mod_cast (mem_Ioc.mp hk).2
    have hkLog := Real.log_le_log (by exact_mod_cast hk₀ : (0 : ℝ) < k) hkN
    have hΛ : ‖V1n k‖ ≤ Real.log (n : ℝ) := by
      unfold V1n
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact ArithmeticFunction.vonMangoldt_le_log.trans hkLog
    calc
      _ ≤ ‖V1n k‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ L := by
        rw [norm_one]
        dsimp only [L, logScale]
        linarith only [hΛ]
  have hIntegral :
      (∫ y in a..c, ‖shortWindow h principalCoefficient y + zeroWindow d h Z ρ y‖^2) ≤ Efull := by
    have hInt := window_zero_norm_sq_integrable M (n - h) h hNat d Z ρ principalCoefficient
      hd hM (fun i _ => (hρ i).1) (fun i _ => (hρ i).2)
    have hPointwise (y : ℝ) (hy : y ∈ Set.Icc a c) :
        ‖shortWindow h principalCoefficient y + zeroWindow d h Z ρ y‖ ≤ A * d * L := by
      have hM₄' : (4 : ℝ) ≤ M := by exact_mod_cast hM₄
      exact hPoint hn (hM₄'.trans hy.1) (hy.2.trans hcN)
        (hhM.trans (by linarith [hy.1])) (hdM.trans (by linarith [hy.1]))
    calc
      _ ≤ ∫ _y in a..c, (A * d * L)^2 :=
        intervalIntegral.integral_mono_on hac hInt intervalIntegrable_const
          (fun y hy => pow_le_pow_left₀ (norm_nonneg _) (hPointwise y hy) 2)
      _ = (c - a) * (A * d * L)^2 := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ Efull := mul_le_mul_of_nonneg_right (by linarith only [hcN, ha₀]) (sq_nonneg _)
  have hFull : (∑ f ∈ F, ∫ y in a..c,
      ‖shortWindow h principalCoefficient y + zeroWindow d h (full f) ρ y‖^2) ≤ Efull := by
    simpa only [F, Finset.sum_singleton, full] using hIntegral
  have hRest : (∑ f ∈ F, ∫ y in a..c, ‖zeroWindow d h (full f \ near f) ρ y‖^2) ≤
      Erest := by
    have hCover' := hCoverN (M := a) (b := c) (h := (h : ℝ)) (δ := d)
      hMlo hac hcN hMin hhM hd hdM
    simpa only [F, Finset.sum_singleton, full, near, Finset.sdiff_empty, zeroWindow, Z,
      principalZeros, ordinateCutoff, ρ, Erest, L, logScale, PacketFixedWindowMoment.logScale]
      using hCover'
  have hGeneral := corrected_fourier_sum_le F full near (fun _ => ρ)
    (fun _ => principalCoefficient) hh hMn d r L 0 1 Efull Erest hd hM hr hRadius hL
    (fun _ _ => by simp [near]) (fun _ _ i _ => hρ i) (fun _ _ k hk => hCoeff k hk)
    (by simp [F, near]) (by simp [F]) hFull hRest
  have hPlain :
      (∫ t in (-r)..r, ‖GoldbachWindow.poly (n + 1)
        (clippedPrefix M n principalCoefficient) t‖^2) ≤
        16 * (Efull + Erest) / (h : ℝ)^2 + 16 * (h : ℝ) * L^2 := by
    simpa [F, near, correctedFourier] using hGeneral
  have hBand : (n : ℝ)^(1 / 5 : ℝ) * (1 : ℝ)^2 ≤ (h : ℝ) := by
    simp only [one_pow, mul_one]
    exact (Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num : (1 / 5 : ℝ) ≤ 7 / 20)).trans hMin
  have hQUpper : (1 : ℝ)^2 ≤ (n : ℝ)^(3 / 5 : ℝ) := by
    rw [one_pow]
    exact Real.one_le_rpow hn₁ (by norm_num)
  have hLimit := primitive_remainder_ledger_le hn 0 1 (h : ℝ) (16 * A^2) 0 0 R Erest
    (by positivity) (by norm_num) (by norm_num) hMin hBand hUpper hQUpper le_rfl
    hAbsFormula (by simpa only [Nat.mul_zero, zero_add] using hAbsNear)
  calc
    _ = ∫ t in (-r)..r, ‖GoldbachWindow.poly (n + 1)
        (clippedPrefix M n principalCoefficient) t‖^2 := by
      simp_rw [clipped_principal_eq_mangoldt_tail]
    _ ≤ 16 * (Efull + Erest) / (h : ℝ)^2 + 16 * (h : ℝ) * L^2 := hPlain
    _ = 16 * Erest / (h : ℝ)^2 + (16 * A^2) * (n : ℝ) * d^2 * L^2 / (h : ℝ)^2 +
        16 * (h : ℝ) * L^2 := by dsimp only [Efull]; ring
    _ ≤ 16 * Erest / (h : ℝ)^2 + (16 * A^2) * (n : ℝ) * d^2 * L^2 / (h : ℝ)^2 +
        16 * ((h : ℝ) + 1) * L^2 := by nlinarith only [sq_nonneg L]
    _ ≤ _ := by
      simpa only [one_pow, mul_one, one_mul, zero_pow (by decide : (2 : ℕ) ≠ 0),
        mul_zero, zero_div, add_zero, d, L, mul_div_assoc] using hLimit


end

end PacketPrimitiveWindowBand

end
end

section
section

open Finset DirichletCharacter GoldbachWindow
open OAI.Ostmann (PrimitiveComplexCharacter V1 Vl)
open GoldbachTwistedMellin (additiveWeight)
open PacketClippedFixedWindow (clippedPrefix smoothedMode poly_clipped_add_modes)
open PacketFixedWindowArithmetic (primitiveMangoldtTail principalTail primitiveMangoldtTail_continuous)
open PacketFixedWindowPhysical (arcProfile primitiveTag primitiveTag_injective
  primitiveModeCoefficient primitiveWindowCoefficient primitiveWindowCoefficient_of_dvd
  primitiveWindowCoefficient_eq_zero_of_not_dvd)
open scoped Classical BigOperators

noncomputable section

namespace PacketFixedWindowReindex

set_option maxHeartbeats 2500000 in
abbrev Mode := Σ _χ : PrimitiveComplexCharacter, ℕ

set_option maxHeartbeats 2500000 in
def familyTag (χ : PrimitiveComplexCharacter) : Σ r : ℕ, DirichletCharacter ℂ r :=
  ⟨χ.modulus,χ.character⟩

set_option maxHeartbeats 2500000 in
theorem familyTag_injective : Function.Injective familyTag := by
  intro χ ψ h
  cases χ with
  | mk r hr χ hχ h1 =>
    cases ψ with
    | mk s hs ψ hψ h2 =>
      have htag : (⟨r,χ⟩ : Σ j : ℕ, DirichletCharacter ℂ j) = ⟨s,ψ⟩ := h
      obtain ⟨hm,hc⟩ := Sigma.mk.inj_iff.mp htag
      subst s
      have he : χ = ψ := eq_of_heq hc
      subst ψ
      rfl

set_option maxHeartbeats 2500000 in
def modeFourier (M n : ℕ) (d : ℝ) (i : Mode) (β : ℝ) : ℂ :=
  GoldbachWindow.poly (n+1) (clippedPrefix M n (smoothedMode d ((V1 i.1).zeros i.2))) β

set_option maxHeartbeats 2500000 in
def nearProfile (M n : ℕ) (d : ℝ) (F : Finset PrimitiveComplexCharacter)
    (near : PrimitiveComplexCharacter → Finset ℕ) (r : ℕ) (ψ : DirichletCharacter ℂ r)
    (β : ℝ) : ℂ :=
  ∑ i ∈ (F.sigma near).filter (fun i => familyTag i.1 = ⟨r,ψ⟩), modeFourier M n d i β

set_option maxHeartbeats 2500000 in
def correctedProfile (M n : ℕ) (d : ℝ) (F : Finset PrimitiveComplexCharacter)
    (near : PrimitiveComplexCharacter → Finset ℕ) (r : ℕ) (ψ : DirichletCharacter ℂ r)
    (β : ℝ) : ℂ :=
  primitiveMangoldtTail M n r ψ β + nearProfile M n d F near r ψ β

set_option maxHeartbeats 2500000 in
private theorem poly_continuous (N : ℕ) (b : ℕ → ℂ) :
    Continuous (GoldbachWindow.poly N b) := by
  unfold GoldbachWindow.poly
  refine continuous_finsetSum _ (fun j _ => ?_)
  change Continuous (fun t : ℝ => b j * PacketFixedWindowPole.polePhase ((j : ℝ)*t))
  unfold PacketFixedWindowPole.polePhase
  fun_prop

set_option maxHeartbeats 2500000 in
theorem modeFourier_continuous (M n : ℕ) (d : ℝ) (i : Mode) :
    Continuous (modeFourier M n d i) := poly_continuous _ _

set_option maxHeartbeats 2500000 in
theorem correctedProfile_continuous (M n : ℕ) (d : ℝ) (F : Finset PrimitiveComplexCharacter)
    (near : PrimitiveComplexCharacter → Finset ℕ) (r : ℕ) (ψ : DirichletCharacter ℂ r) :
    Continuous (correctedProfile M n d F near r ψ) := by
  exact (primitiveMangoldtTail_continuous M n r ψ).add
    (continuous_finsetSum _ (fun i _ => modeFourier_continuous M n d i))

set_option maxHeartbeats 2500000 in
theorem nearProfile_principal_zero (M n r : ℕ) (d : ℝ) (F : Finset PrimitiveComplexCharacter)
    (near : PrimitiveComplexCharacter → Finset ℕ) (β : ℝ) :
    nearProfile M n d F near r (1 : DirichletCharacter ℂ r) β = 0 := by
  unfold nearProfile
  apply sum_eq_zero
  intro i hi
  have htag := (mem_filter.mp hi).2
  let χ := i.1
  change (⟨χ.modulus,χ.character⟩ : Σ j : ℕ, DirichletCharacter ℂ j) = ⟨r,1⟩ at htag
  obtain ⟨hr,hχ⟩ := Sigma.mk.inj_iff.mp htag
  subst r
  exact (χ.nontrivial (eq_of_heq hχ)).elim

set_option maxHeartbeats 2500000 in
theorem correctedProfile_principal (M n r : ℕ) (d : ℝ) (F : Finset PrimitiveComplexCharacter)
    (near : PrimitiveComplexCharacter → Finset ℕ) (β : ℝ) :
    correctedProfile M n d F near r (1 : DirichletCharacter ℂ r) β =
      primitiveMangoldtTail M n r 1 β := by
  rw [correctedProfile, nearProfile_principal_zero, add_zero]

set_option maxHeartbeats 2500000 in
private theorem nearProfile_on_family (M n : ℕ) (d : ℝ) (F : Finset PrimitiveComplexCharacter)
    (near : PrimitiveComplexCharacter → Finset ℕ) (χ : PrimitiveComplexCharacter)
    (hχ : χ ∈ F) (β : ℝ) :
    nearProfile M n d F near χ.modulus χ.character β =
      ∑ j ∈ near χ, modeFourier M n d ⟨χ,j⟩ β := by
  unfold nearProfile
  rw [Finset.sum_filter, Finset.sum_sigma]
  calc
    _ = ∑ ψ ∈ F, if ψ = χ then (∑ j ∈ near ψ, modeFourier M n d ⟨ψ,j⟩ β) else 0 := by
      apply sum_congr rfl
      intro ψ _
      by_cases h : ψ = χ
      · subst ψ
        simp [familyTag]
      · have htag : familyTag ψ ≠ ⟨χ.modulus, χ.character⟩ := fun e =>
          h (familyTag_injective e)
        simp [h, htag]
    _ = _ := by simp [hχ]

set_option maxHeartbeats 2500000 in
private theorem primitiveMangoldtTail_on_character (M n : ℕ) (χ : PrimitiveComplexCharacter)
    (β : ℝ) :
    primitiveMangoldtTail M n χ.modulus χ.character β =
      GoldbachWindow.poly (n+1) (clippedPrefix M n (Vl χ)) β := by
  have hmod : χ.modulus ≠ 1 := fun h => χ.nontrivial (DirichletCharacter.level_one' χ.character h)
  unfold primitiveMangoldtTail principalTail GoldbachWindow.poly
  rw [if_neg hmod, sub_zero]
  simp_rw [clippedPrefix, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hs : (range (n+1)).filter (fun m => M < m ∧ m ≤ n) = Ioc M n := by
    ext m
    simp only [mem_filter, mem_range, mem_Ioc]
    omega
  rw [hs] <;> rfl

set_option maxHeartbeats 2500000 in
theorem correctedProfile_on_family (M n : ℕ) (d : ℝ) (F : Finset PrimitiveComplexCharacter)
    (near : PrimitiveComplexCharacter → Finset ℕ) (χ : PrimitiveComplexCharacter)
    (hχ : χ ∈ F) (β : ℝ) :
    correctedProfile M n d F near χ.modulus χ.character β =
      PacketPrimitiveWindowBand.correctedFourier M n d (near χ) (V1 χ).zeros (Vl χ) β := by
  unfold correctedProfile PacketPrimitiveWindowBand.correctedFourier
  rw [nearProfile_on_family M n d F near χ hχ, primitiveMangoldtTail_on_character,
    poly_clipped_add_modes] <;> rfl

set_option maxHeartbeats 2500000 in
private theorem changeLevel_family_cast {r s q : ℕ} (h : r = s) (hr : r ∣ q) (hs : s ∣ q)
    (χ : DirichletCharacter ℂ r) :
    changeLevel hs (cast (congrArg (DirichletCharacter ℂ) h) χ) = changeLevel hr χ := by
  subst s
  rfl

set_option maxHeartbeats 2500000 in
private theorem primitiveTag_changeLevel_eq_familyTag {q : ℕ} [NeZero q]
    (χ : PrimitiveComplexCharacter) (h : χ.modulus ∣ q) :
    primitiveTag (changeLevel h χ.character) = familyTag χ := by
  let ψ := changeLevel h χ.character
  have hmod : ψ.conductor = χ.modulus := (conductor_changeLevel χ.character h).trans χ.primitive
  change (⟨ψ.conductor,ψ.primitiveCharacter⟩ : Σ r : ℕ, DirichletCharacter ℂ r) =
    ⟨χ.modulus,χ.character⟩
  refine Sigma.ext hmod ?_
  have hChar : cast (congrArg (DirichletCharacter ℂ) hmod) ψ.primitiveCharacter = χ.character := by
    apply changeLevel_injective (R := ℂ) h
    calc
      _ = changeLevel ψ.conductor_dvd_level ψ.primitiveCharacter :=
        changeLevel_family_cast hmod ψ.conductor_dvd_level h ψ.primitiveCharacter
      _ = ψ := changeLevel_primitiveCharacter ψ
      _ = _ := rfl
  exact (cast_heq (congrArg (DirichletCharacter ℂ) hmod) ψ.primitiveCharacter).symm.trans
    (heq_of_eq hChar)

set_option maxHeartbeats 2500000 in
private theorem arcProfile_add (q a : ℕ)
    (F G : (r : ℕ) → DirichletCharacter ℂ r → ℝ → ℂ) (β : ℝ) :
    arcProfile q a (fun r ψ β => F r ψ β + G r ψ β) β =
      arcProfile q a F β + arcProfile q a G β := by
  by_cases hq : q = 0
  · simp [arcProfile,hq]
  · simp only [arcProfile, dif_neg hq, add_mul, sum_add_distrib]

set_option maxHeartbeats 2500000 in
theorem arcProfile_near_reindex (M n q a : ℕ) (d : ℝ) (F : Finset PrimitiveComplexCharacter)
    (near : PrimitiveComplexCharacter → Finset ℕ) (β : ℝ) :
    arcProfile q a (nearProfile M n d F near) β =
      ∑ i ∈ F.sigma near, primitiveModeCoefficient (fun j : Mode => j.1.modulus)
        (fun j => j.1.character) i q a * modeFourier M n d i β := by
  classical
  by_cases hq : q = 0
  · subst q
    simp [arcProfile, primitiveModeCoefficient, PacketFixedWindowPhysical.primitiveWindowCoefficient]
  letI : NeZero q := ⟨hq⟩
  rw [arcProfile, dif_neg hq]
  unfold nearProfile
  simp_rw [Finset.sum_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i hi
  have hp : 0 < i.1.modulus := i.1.positive
  letI : NeZero i.1.modulus := ⟨hp.ne'⟩
  change (∑ ψ : DirichletCharacter ℂ q,
      if familyTag i.1 = primitiveTag ψ then modeFourier M n d i β *
        additiveWeight (a : ZMod q) ψ else 0) =
    primitiveModeCoefficient (fun j : Mode => j.1.modulus) (fun j => j.1.character) i q a *
      modeFourier M n d i β
  rw [primitiveModeCoefficient, dif_pos hp]
  by_cases hd : i.1.modulus ∣ q
  · let ψ₀ := changeLevel hd i.1.character
    have he : primitiveTag ψ₀ = familyTag i.1 := primitiveTag_changeLevel_eq_familyTag i.1 hd
    calc
      _ = (if familyTag i.1 = primitiveTag ψ₀ then modeFourier M n d i β *
            additiveWeight (a : ZMod q) ψ₀ else 0) := by
        apply Finset.sum_eq_single ψ₀
        · intro ψ _ hne
          apply if_neg
          intro htag
          exact hne (primitiveTag_injective q (htag.symm.trans he.symm))
        · intro hNot
          exact (hNot (mem_univ _)).elim
      _ = _ := by
        rw [if_pos he.symm, primitiveWindowCoefficient_of_dvd i.1.character hd]
        exact mul_comm _ _
  · rw [primitiveWindowCoefficient_eq_zero_of_not_dvd i.1.character hd, zero_mul]
    apply Finset.sum_eq_zero
    intro ψ _
    apply if_neg
    intro htag
    have he : i.1.modulus = ψ.conductor := congrArg Sigma.fst htag
    apply hd
    rw [he]
    exact ψ.conductor_dvd_level

set_option maxHeartbeats 2500000 in
theorem arcProfile_corrected_sub (M n q a : ℕ) (d : ℝ) (F : Finset PrimitiveComplexCharacter)
    (near : PrimitiveComplexCharacter → Finset ℕ) (β : ℝ) :
    arcProfile q a (correctedProfile M n d F near) β -
      arcProfile q a (primitiveMangoldtTail M n) β =
      ∑ i ∈ F.sigma near, primitiveModeCoefficient (fun j : Mode => j.1.modulus)
        (fun j => j.1.character) i q a * modeFourier M n d i β := by
  unfold correctedProfile
  rw [arcProfile_add, add_sub_cancel_left, arcProfile_near_reindex]

set_option maxHeartbeats 2500000 in
theorem arcProfile_primitive_eq_corrected_sub (M n q a : ℕ) (d : ℝ) (F : Finset PrimitiveComplexCharacter)
    (near : PrimitiveComplexCharacter → Finset ℕ) (β : ℝ) :
    arcProfile q a (primitiveMangoldtTail M n) β =
      arcProfile q a (correctedProfile M n d F near) β -
        arcProfile q a (nearProfile M n d F near) β := by
  unfold correctedProfile
  rw [arcProfile_add, add_sub_cancel_right]

end PacketFixedWindowReindex

end

end

section

open Complex Finset Filter MeasureTheory DirichletCharacter
open OAI.Ostmann (PrimitiveComplexCharacter V1)
open Goldbach (regularizedL)
open PacketFixedWindowPole (polePhase)
open PacketFixedWindowPhysical (maskedEnergy strictPacket packetLength closedNumerators bandEnergy
  poleOddPart binaryLog binaryLog_pos oddGridConstant oddGridConstant_pos primitiveModeCoefficient
  primitiveWindowCoefficient_eq_zero_of_smallOdd primitive_near_family_energy_le)
open scoped BigOperators Interval Topology

noncomputable section

namespace PacketFixedWindowReindex

set_option maxHeartbeats 2500000 in
private theorem polePhase_add_mode (x y : ℝ) : polePhase (x+y) = polePhase x * polePhase y := by
  unfold polePhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 2500000 in
private theorem polePhase_nat_mode (k : ℕ) : polePhase (k : ℝ) = 1 := by
  unfold polePhase
  have h : (((2*Real.pi*(k : ℝ) : ℝ) : ℂ) * Complex.I) =
      ((k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

set_option maxHeartbeats 2500000 in
private theorem poly_periodic_mode (N : ℕ) (b : ℕ → ℂ) :
    Function.Periodic (GoldbachWindow.poly N b) (1 : ℝ) := by
  intro t
  unfold GoldbachWindow.poly
  apply sum_congr rfl
  intro k _
  change b k * polePhase ((k : ℝ)*(t+1)) = b k * polePhase ((k : ℝ)*t)
  rw [mul_add, mul_one, polePhase_add_mode, polePhase_nat_mode, mul_one]

set_option maxHeartbeats 2500000 in
theorem modeFourier_bandEnergy_le (M n : ℕ) (d W : ℝ) (hd : 0 < d)
    (hM : 1+d ≤ (M : ℝ)) (hW₀ : 0 ≤ W) (hW : W ≤ 1/2) (i : Mode) :
    bandEnergy (modeFourier M n d i) W ≤ (n : ℝ) := by
  let f := modeFourier M n d i
  have hF : Continuous f := modeFourier_continuous M n d i
  have hPer : Function.Periodic f (1 : ℝ) := poly_periodic_mode _ _
  have hPerNorm : Function.Periodic (fun t => ‖f t‖^2) (1 : ℝ) := by
    intro t
    change ‖f (t+1)‖^2 = ‖f t‖^2
    rw [hPer t]
  have hLen : W ≤ -W+1 := by linarith only [hW]
  have hJoin : -W ≤ -W+1 := by linarith
  have hSet : Set.Ioc (-W) W ⊆ Set.Ioc (-W) (-W+1) :=
    fun _ h => ⟨h.1,h.2.trans hLen⟩
  calc
    _ ≤ ∫ t in (-W)..(-W+1), ‖f t‖^2 := by
      unfold bandEnergy
      rw [intervalIntegral.integral_of_le (neg_le_self hW₀), intervalIntegral.integral_of_le hJoin]
      exact setIntegral_mono_set
        ((hF.norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) (Filter.Eventually.of_forall hSet)
    _ = ∫ t in (0 : ℝ)..1, ‖f t‖^2 := by
      simpa only [zero_add] using hPerNorm.intervalIntegral_add_eq (-W) 0
    _ ≤ _ := PacketClippedFixedWindow.smoothedMode_full_energy_le M n d ((V1 i.1).zeros i.2)
      hd hM ((V1 i.1).in_strip i.2).1 ((V1 i.1).in_strip i.2).2.le

set_option maxHeartbeats 2500000 in
private theorem logScale_le_three_binaryLog {n : ℕ} (hn : 1 ≤ n) :
    1+Real.log (n : ℝ) ≤ 3*(binaryLog n : ℝ) := by
  have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  have hU : (1 : ℝ) ≤ binaryLog n := by exact_mod_cast binaryLog_pos n
  have hP : (n : ℝ) ≤ (2 : ℝ)^(binaryLog n + 1) := by
    exact_mod_cast (Nat.le_add_right n 2).trans
      (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) (n+2)).le
  have h := Real.log_le_log hN hP
  rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at h
  have h₂ : Real.log (2 : ℝ) ≤ 1 := by
    simpa only [show (2 : ℝ)-1 = 1 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have h₂' := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (binaryLog n : ℝ)+1 by positivity)
  linarith only [h,h₂',hU]

set_option maxHeartbeats 2500000 in
private theorem near_band_budget_arithmetic (n p : ℕ) (D N : ℝ) (hn : 1 ≤ n)
    (hD : 0 ≤ D) (hN : 0 ≤ N) (hCount : N ≤ D*(1+Real.log (n : ℝ))^p) :
    N * (27*oddGridConstant/(binaryLog n : ℝ)^(2*p+8)) * (N*(n : ℝ)) ≤
      (27*oddGridConstant*D^2*(3 : ℝ)^(2*p+8))*(n : ℝ)/(1+Real.log (n : ℝ))^8 := by
  let L := 1+Real.log (n : ℝ)
  let u := (binaryLog n : ℝ)
  let A := 2*p+8
  have hL : 0 < L := by
    dsimp [L]
    linarith only [Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)]
  have hu : 0 < u := by dsimp only [u]; exact_mod_cast binaryLog_pos n
  have hFactor : 0 ≤ 27*oddGridConstant*(n : ℝ) := by
    have := oddGridConstant_pos
    positivity
  have hCountSq : N^2 ≤ D^2*L^(2*p) := calc
    _ ≤ (D*L^p)^2 := pow_le_pow_left₀ hN hCount 2
    _ = _ := by rw [mul_pow,← pow_mul, Nat.mul_comm]
  have hPow := pow_le_pow_left₀ hL.le (logScale_le_three_binaryLog hn) A
  change L^A ≤ ((3 : ℝ)*u)^A at hPow
  rw [mul_pow] at hPow
  have hDiv : L^A/u^A ≤ (3 : ℝ)^A := (div_le_iff₀ (pow_pos hu _)).mpr hPow
  have hInv : 1/u^A ≤ (3 : ℝ)^A/L^A := by
    apply (le_div_iff₀ (pow_pos hL _)).mpr
    simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using hDiv
  change N*(27*oddGridConstant/u^A)*(N*(n : ℝ)) ≤
    (27*oddGridConstant*D^2*(3 : ℝ)^A)*(n : ℝ)/L^8
  calc
    _ = (27*oddGridConstant*(n : ℝ)) * (N^2*(1/u^A)) := by ring
    _ ≤ (27*oddGridConstant*(n : ℝ)) * ((D^2*L^(2*p))*((3 : ℝ)^A/L^A)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hCountSq hInv (by positivity) (by positivity)) hFactor
    _ = _ := by
      have hA : L^A = L^(2*p)*L^8 := pow_add _ _ _
      rw [hA]
      field_simp [hL.ne'] <;> ring

set_option maxHeartbeats 900000 in
theorem nearProfile_physical_band_energy_le (M n P p B : ℕ)
    (Q : Finset ℕ) (hQ : Q ⊆ Icc 1 P) (hn : 1 ≤ n) (hP : P^2 ≤ n)
    (d W D : ℝ) (hd : 0 < d) (hM : 1+d ≤ (M : ℝ)) (hW₀ : 0 ≤ W) (hW : W ≤ 1/2) (hD : 0 ≤ D)
    (hB : 640*((2*p+8)+3) ≤ B)
    (mask : ℕ → ℕ → Set ℝ) (hMask : ∀ q a, MeasurableSet (mask q a))
    (hSupp : ∀ q ∈ Q, ∀ a ∈ closedNumerators q, ∀ t ∈ mask q a, |t-(a : ℝ)/q| ≤ W)
    (hPacket : ∀ q ∈ Q, ∀ a ∈ closedNumerators q, mask q a ⊆ strictPacket (packetLength n))
    (F : Finset PrimitiveComplexCharacter) (near : PrimitiveComplexCharacter → Finset ℕ)
    (hCap : ∀ χ ∈ F, χ.modulus ≤ PacketLargeSieveSmallOdd.denominatorCap n)
    (hHeight : ∀ χ ∈ F, ∀ j ∈ near χ,
      |((V1 χ).zeros j).im| ≤ 2*(n : ℝ) ∧
        1-PacketLargeSieveSmallOdd.realGap n < ((V1 χ).zeros j).re)
    (hCount : ((F.sigma near).card : ℝ) ≤ D*(1+Real.log (n : ℝ))^p)
    (hNoSmall : ∀ (r : ℕ) [NeZero r], r ≤ PacketLargeSieveSmallOdd.denominatorCap n →
      poleOddPart r ≤ binaryLog n^B →
      ∀ (χ : DirichletCharacter ℂ r), χ.IsPrimitive → ∀ z : ℂ, |z.im| ≤ 2*(n : ℝ) →
        1-PacketLargeSieveSmallOdd.realGap n < z.re → regularizedL χ z ≠ 0) :
    maskedEnergy Q mask (fun q a => PacketFixedWindowPhysical.arcProfile q a (nearProfile M n d F near)) ≤
      (27*oddGridConstant*D^2*(3 : ℝ)^(2*p+8))*(n : ℝ)/(1+Real.log (n : ℝ))^8 := by
  let S := F.sigma near
  let r (i : Mode) := i.1.modulus
  let χ (i : Mode) : DirichletCharacter ℂ (r i) := i.1.character
  let f := modeFourier M n d
  let A := 2*p+8
  let K := 27*oddGridConstant/(binaryLog n : ℝ)^A
  have hK : 0 ≤ K := div_nonneg (mul_nonneg (by norm_num) oddGridConstant_pos.le) (by positivity)
  have hSmall : ∀ q ∈ Q, poleOddPart q ≤ binaryLog n ^ B → ∀ i ∈ S,
      ∀ a ∈ closedNumerators q, primitiveModeCoefficient r χ i q a = 0 := by
    intro q hq hOdd i hi a ha
    obtain ⟨hiF,hiNear⟩ := Finset.mem_sigma.mp hi
    have hp : 0 < r i := i.1.positive
    letI : NeZero (r i) := ⟨hp.ne'⟩
    have hqPos : 0 < q := (mem_Icc.mp (hQ hq)).1
    let z := (V1 i.1).zeros i.2
    have hz : regularizedL (χ i) z = 0 := by
      unfold regularizedL
      rw [if_neg i.1.nontrivial]
      exact (V1 i.1).actual_zero i.2
    have hh := hHeight i.1 hiF i.2 hiNear
    rw [primitiveModeCoefficient,dif_pos hp]
    exact primitiveWindowCoefficient_eq_zero_of_smallOdd (χ i) z hz hqPos hOdd
      (fun h => hNoSmall (r i) (hCap i.1 hiF) h (χ i) i.1.primitive z hh.1 hh.2) a
  have hPhys := primitive_near_family_energy_le S n P A B Q hQ hP hB mask W hW₀ hMask hSupp
    hPacket r (fun i _ => i.1.positive) χ (fun i _ => i.1.primitive) hSmall f
    (fun i => modeFourier_continuous M n d i)
  have hModes : (∑ i ∈ S, bandEnergy (f i) W) ≤ (S.card : ℝ) * (n : ℝ) := by
    calc
      _ ≤ ∑ _i ∈ S, (n : ℝ) := sum_le_sum (fun i _ => modeFourier_bandEnergy_le M n d W hd hM hW₀ hW i)
      _ = _ := by simp [nsmul_eq_mul]
  calc
    _ = maskedEnergy Q mask (fun q a β => ∑ i ∈ S, primitiveModeCoefficient r χ i q a * f i β) := by
      simp only [maskedEnergy,arcProfile_near_reindex,S,r,χ,f]
    _ ≤ (S.card : ℝ) * K * ∑ i ∈ S, bandEnergy (f i) W := hPhys
    _ ≤ (S.card : ℝ) * K * ((S.card : ℝ)*(n : ℝ)) :=
      mul_le_mul_of_nonneg_left hModes (mul_nonneg (Nat.cast_nonneg _) hK)
    _ ≤ _ := near_band_budget_arithmetic n p D _ hn hD (Nat.cast_nonneg _) hCount

set_option maxHeartbeats 2500000 in
theorem nearProfile_continuous (M n : ℕ) (d : ℝ) (F : Finset PrimitiveComplexCharacter)
    (near : PrimitiveComplexCharacter → Finset ℕ) (r : ℕ) (ψ : DirichletCharacter ℂ r) :
    Continuous (nearProfile M n d F near r ψ) :=
  continuous_finsetSum _ (fun i _ => modeFourier_continuous M n d i)

set_option maxHeartbeats 2500000 in
private theorem maskedEnergy_sub_le (Q : Finset ℕ) (mask : ℕ → ℕ → Set ℝ)
    (hMask : ∀ q a, MeasurableSet (mask q a))
    (f g : ℕ → ℕ → ℝ → ℂ) (hf : ∀ q a, Continuous (f q a)) (hg : ∀ q a, Continuous (g q a)) :
    maskedEnergy Q mask (fun q a β => f q a β - g q a β) ≤
      2 * (maskedEnergy Q mask f + maskedEnergy Q mask g) := by
  let seq (i : Fin 2) (q a : ℕ) (β : ℝ) :=
    if i = 0 then f q a β else -g q a β
  have hSeq (i : Fin 2) (q a : ℕ) : Continuous (seq i q a) := by
    by_cases hi : i = 0
    · simpa only [seq, if_pos hi] using hf q a
    · simpa only [seq, if_neg hi, Function.comp_def] using continuous_neg.comp (hg q a)
  have h := PacketFixedWindowPhysical.maskedEnergy_sum_le (univ : Finset (Fin 2))
    Q mask hMask seq hSeq
  simpa [Fin.sum_univ_two, seq, sub_eq_add_neg, maskedEnergy, norm_neg] using h

set_option maxHeartbeats 2500000 in
theorem primitiveProfile_physical_band_energy_le (M n : ℕ) (d : ℝ)
    (F : Finset PrimitiveComplexCharacter) (near : PrimitiveComplexCharacter → Finset ℕ)
    (Q : Finset ℕ) (mask : ℕ → ℕ → Set ℝ) (hMask : ∀ q a, MeasurableSet (mask q a))
    (E N : ℝ)
    (hCorrected : maskedEnergy Q mask
      (fun q a => PacketFixedWindowPhysical.arcProfile q a (correctedProfile M n d F near)) ≤ E)
    (hNear : maskedEnergy Q mask
      (fun q a => PacketFixedWindowPhysical.arcProfile q a (nearProfile M n d F near)) ≤ N) :
    maskedEnergy Q mask
      (fun q a => PacketFixedWindowPhysical.arcProfile q a
        (PacketFixedWindowArithmetic.primitiveMangoldtTail M n)) ≤ 2*(E+N) := by
  let f := fun q a => PacketFixedWindowPhysical.arcProfile q a (correctedProfile M n d F near)
  let g := fun q a => PacketFixedWindowPhysical.arcProfile q a (nearProfile M n d F near)
  have hf : ∀ q a, Continuous (f q a) := fun q a =>
    PacketFixedWindowPhysical.arcProfile_continuous q a _ (correctedProfile_continuous M n d F near)
  have hg : ∀ q a, Continuous (g q a) := fun q a =>
    PacketFixedWindowPhysical.arcProfile_continuous q a _ (nearProfile_continuous M n d F near)
  have he (q a : ℕ) (β : ℝ) : PacketFixedWindowPhysical.arcProfile q a
      (PacketFixedWindowArithmetic.primitiveMangoldtTail M n) β = f q a β-g q a β :=
    arcProfile_primitive_eq_corrected_sub M n q a d F near β
  calc
    _ = maskedEnergy Q mask (fun q a β => f q a β-g q a β) := by
      simp only [maskedEnergy, he]
    _ ≤ 2 * (maskedEnergy Q mask f + maskedEnergy Q mask g) :=
      maskedEnergy_sub_le Q mask hMask f g hf hg
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hCorrected hNear) (by norm_num)

end PacketFixedWindowReindex

end

end
end

section
section

open Filter Finset MeasureTheory
open scoped BigOperators Interval Topology

namespace PacketFixedWindowAssembly

open PacketFixedWindowPole PacketFixedWindowBands PacketFixedWindowPhysical
open PacketFixedWindowArithmetic
open PacketPrimitiveWindowBand (smoothingLength logScale)

set_option maxHeartbeats 2500000 in
theorem eventually_band_scale_comparison :
    ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ 4 ≤ prefixCut n ∧
      1+smoothingLength n ≤ (prefixCut n : ℝ) ∧
      smoothingLength n ≤ (prefixCut n : ℝ)/2 ∧
      ∀ k : ℕ, prefixCut n+bandWindow n k ≤ n ∧ (bandWindow n k : ℝ) ≤ (prefixCut n : ℝ)/2 := by
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hPow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/100)).comp hNat
  filter_upwards [eventually_ge_atTop (16 : ℕ), hPow.eventually_ge_atTop (16 : ℝ)] with n hn hBig
  let x : ℝ := n
  have hx : 16 ≤ x := by dsimp only [x]; exact_mod_cast hn
  have hx₁ : 1 ≤ x := by linarith
  have hx₀ : 0 < x := by linarith
  change 16 ≤ x^(1/100 : ℝ) at hBig
  have hMlo : x^(99/100 : ℝ) ≤ (prefixCut n : ℝ) := rpow_le_prefixCut n
  have hMhi : (prefixCut n : ℝ) < x^(99/100 : ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
  have hMsmall : x^(99/100 : ℝ) ≤ x/16 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 16)).2
    calc
      _ ≤ x^(99/100 : ℝ)*x^(1/100 : ℝ) :=
        mul_le_mul_of_nonneg_left hBig (Real.rpow_nonneg hx₀.le _)
      _ = x := by rw [← Real.rpow_add hx₀]; norm_num
  have hs : 16 ≤ x^(4/5 : ℝ) := hBig.trans
    (Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num))
  have hs' : 16 ≤ x^(19/100 : ℝ) := hBig.trans
    (Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num))
  have hsM : 4*x^(4/5 : ℝ) ≤ x^(99/100 : ℝ) := by
    calc
      _ ≤ x^(19/100 : ℝ)*x^(4/5 : ℝ) :=
        mul_le_mul_of_nonneg_right ((by norm_num : (4:ℝ) ≤ 16).trans hs')
          (Real.rpow_nonneg hx₀.le _)
      _ = _ := by rw [← Real.rpow_add hx₀, show (19/100 : ℝ)+4/5 = 99/100 by norm_num]
  have hsSlack : 16 ≤ x^(1/5 : ℝ) := hBig.trans
    (Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num))
  have hsN : 16*x^(4/5 : ℝ) ≤ x := by
    calc
      _ ≤ x^(1/5 : ℝ)*x^(4/5 : ℝ) := mul_le_mul_of_nonneg_right hsSlack
        (Real.rpow_nonneg hx₀.le _)
      _ = _ := by rw [← Real.rpow_add hx₀, show (1/5 : ℝ)+4/5 = 1 by norm_num, Real.rpow_one]
  have hdS : smoothingLength n ≤ x^(4/5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num)
  have hd1 : 1 ≤ smoothingLength n := Real.one_le_rpow hx₁ (by norm_num)
  have hS2 : x^(4/5 : ℝ) ≤ (prefixCut n : ℝ)/2 := by linarith only [hs,hsM,hMlo]
  have hM4 : (4 : ℝ) ≤ (prefixCut n : ℝ) := by linarith only [hs,hsM,hMlo]
  refine ⟨by omega, by exact_mod_cast hM4, by linarith only [hd1,hdS,hS2],
    hdS.trans hS2, ?_⟩
  intro k
  have hh := bandWindow_le_two_four_fifths (show 1 ≤ n by omega) k

  change (bandWindow n k : ℝ) ≤ 2*x^(4/5 : ℝ) at hh
  have hhM : (bandWindow n k : ℝ) ≤ (prefixCut n : ℝ)/2 := by
    linarith only [hh,hsM,hMlo]
  have hFit : (prefixCut n : ℝ)+(bandWindow n k : ℝ) ≤ (n : ℝ) := by
    change (prefixCut n : ℝ)+(bandWindow n k : ℝ) ≤ x
    linarith only [hh,hsN,hMsmall,hMhi,hx]
  exact ⟨by exact_mod_cast hFit, hhM⟩


set_option maxHeartbeats 2500000 in
theorem band_energy_to_exact_residual (C : ℝ) (hC : 0 ≤ C)
    (hPerBand : ∀ᶠ n : ℕ in atTop, ∀ k ∈ bandIndices n,
      maskedEnergy (bandModuli n k) (shortCell n)
        (fun q a => arcProfile q a (primitiveMangoldtTail (prefixCut n) n)) ≤
          C*(n : ℝ)/(logScale n)^4) :
    ∀ᶠ n : ℕ in atTop,
      residualEnergy (prefixCut n) n (vonMangoldtTail (prefixCut n) n) ≤ energyUnit n := by
  let D : ℝ := 2*(C+32)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hTiny := eventual_absorb_one_log (bandCountConstant*D) (1/256000000) (by norm_num)
  filter_upwards [eventually_ge_atTop (2 : ℕ), hPerBand, eventually_bandPrimePowerBudget_le 4, hTiny]
    with n hn hPrimitive hPower hTiny
  let L := 1 + Real.log (n : ℝ)
  have hn₁ : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
  have hL : 0 < L := by dsimp only [L]; linarith only [Real.log_nonneg hnR]
  have hBand (k : ℕ) (hk : k ∈ bandIndices n) :
      maskedEnergy (bandModuli n k) (shortCell n)
        (fun q a => offsetResidual (prefixCut n) n q a (vonMangoldtTail (prefixCut n) n)) ≤
          D*(n : ℝ)/L^4 := by
    apply (band_tail_residual_energy_le_primitive n k hn₁).trans
    calc
      _ ≤ 2*(C*(n : ℝ)/L^4 + 32*(n : ℝ)/L^4) :=
        mul_le_mul_of_nonneg_left (add_le_add (hPrimitive k hk) (hPower k)) (by norm_num)
      _ = _ := by dsimp only [D]; ring
  have hGlobal := maskedEnergy_le_of_bandResidual n 3 hn₁ D hD (shortCell n)
    (shortCell_measurable n) (fun q a =>
      offsetResidual (prefixCut n) n q a (vonMangoldtTail (prefixCut n) n))
    (fun q a => offsetResidual_continuous (prefixCut n) n q a
      (vonMangoldtTail_continuous (prefixCut n) n)) hBand
  rw [residualEnergy_eq_maskedEnergy]
  refine (hGlobal.trans hTiny).trans_eq ?_
  change (1/256000000 : ℝ)*(n : ℝ)/L^2 = (n : ℝ)/(256000000*L^2)
  field_simp [hL.ne'] <;> ring

end PacketFixedWindowAssembly

end
end

section

open Filter Finset MeasureTheory OAI.Ostmann
open scoped BigOperators Interval Topology

namespace PacketFixedWindowAssembly

open PacketFixedWindowPole PacketFixedWindowBands PacketFixedWindowPhysical
open PacketFixedWindowArithmetic PacketFixedWindowReindex
open PacketFixedWindowCount
open PacketPrimitiveWindowBand

set_option maxHeartbeats 2500000 in
theorem eventually_exact_primitive_band_masks :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ k ∈ bandIndices n,
      maskedEnergy (bandModuli n k) (shortCell n)
        (fun q a => arcProfile q a (primitiveMangoldtTail (prefixCut n) n)) ≤
          C*(n : ℝ)/(logScale n)^4 := by
  classical
  obtain ⟨R, hR, hWindow⟩ := PacketFixedWindowMoment.eventually_primitive_smoothed_cover
  obtain ⟨D, hD, hFourier⟩ := eventually_primitive_band_energy R hR.le
  obtain ⟨E, hE, hPrincipal⟩ := eventually_principal_band_energy
  obtain ⟨J, hJ, hNearCount⟩ := eventually_primitive_near_count
  let p : ℕ := 12013
  let B : ℕ := 640*(2*p+8+3)
  let K : ℝ := 27*oddGridConstant*J^2*(3 : ℝ)^(2*p+8)
  have hK : 0 ≤ K := by
    dsimp only [K]
    have := oddGridConstant_pos
    positivity
  have hNo := PacketLargeSieveSmallOdd.eventually_noSmallNearZeros B
  refine ⟨2*(8*(E+D)+K), by positivity, ?_⟩
  filter_upwards [eventually_band_scale_comparison, hWindow, hFourier, hPrincipal, hNearCount, hNo]
    with n scale hWindowN hFourierN hPrincipalN hNearCountN hNoN
  obtain ⟨hn₂, hM₄, hM₁, hMd, hScale⟩ := scale
  intro k _
  let M := prefixCut n
  let h := bandWindow n k
  let P := bandCap n k
  let W := windowRadius n k
  let Q := bandModuli n k
  let F := primitiveCharacterFamily P
  let d := smoothingLength n
  let near := primitiveNear n
  let corr := correctedProfile M n d F near
  let L := logScale n
  have hn : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hnR
  have hL : 1 ≤ L := by dsimp only [L, logScale]; linarith only [Real.log_nonneg hnR]
  have hd : 0 < d := Real.rpow_pos_of_pos hn₀ _
  have hMlo : (n : ℝ)^(99/100 : ℝ) ≤ (M : ℝ) := rpow_le_prefixCut n
  have hM₂ : (2 : ℝ) < M := by exact_mod_cast (show 2 < M from lt_of_lt_of_le (by decide) hM₄)
  obtain ⟨hFit, hhM⟩ := hScale k
  have hMh : M ≤ n-h := by omega
  have hh : 0 < h := bandWindow_positive hn k
  have hh₀ : (0 : ℝ) < h := by exact_mod_cast hh
  have hP : 1 ≤ P := bandCap_ge_one hn k
  have hPcap : P ≤ shortCap n := bandCap_le_shortCap n k
  have hPn : P ≤ n := hPcap.trans (shortCap_le_n hn)
  have hPM : P ≤ M := hPcap.trans (shortCap_le_prefixCut hn)
  have hQsub : Q ⊆ Icc 1 P := bandModuli_subset_cap n k
  have hPsq : P^2 ≤ n := bandCap_sq_le_n hn k
  have hPsq8 : (P : ℝ)^2 ≤ 8*(n : ℝ) := by
    have h : (P : ℝ)^2 ≤ n := by exact_mod_cast hPsq
    linarith only [h, hnR]
  have hhLo : (n : ℝ)^(7/20 : ℝ) ≤ (h : ℝ) ∧ (n : ℝ)^(1/5 : ℝ)*(P : ℝ)^2 ≤ (h : ℝ) :=
    windowLength_lower n P
  have hhHi : (h : ℝ) ≤ 2*(n : ℝ)^(4/5 : ℝ) :=
    bandWindow_le_two_four_fifths hn k
  have hPsqPow : (P : ℝ)^2 ≤ (n : ℝ)^(3/5 : ℝ) := bandCap_sq_le_power n k
  have hW₀ : 0 ≤ W := windowRadius_nonneg n k
  have hWRadius : 6*(h : ℝ)*W ≤ 1 := by
    unfold W windowRadius
    rw [mul_one_div_cancel (mul_ne_zero (by norm_num) hh₀.ne')]
  have hWHalf : W ≤ 1/2 := by
    have hH₁ : 1 ≤ (h : ℝ) := by exact_mod_cast hh
    have ht : 2 ≤ 6*(h : ℝ) := by linarith only [hH₁]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) ht
  have hFS (χ : PrimitiveComplexCharacter) (hχ : χ ∈ F) : χ.modulus ≤ P :=
    mem_primitiveCharacterFamily.mp hχ
  have hFrem (χ : PrimitiveComplexCharacter) (_ : χ ∈ F) :
      primitiveZeros n χ \ near χ ⊆ (V1 χ).V14 (8*(n : ℝ)^3) :=
    fun i hi => (mem_sdiff.mp hi).1
  have hEx (χ : PrimitiveComplexCharacter) (_ : χ ∈ F) (i : ℕ)
      (hi : i ∈ primitiveZeros n χ \ near χ) (him : |((V1 χ).zeros i).im| ≤ 2*(n : ℝ)) :
      ((V1 χ).zeros i).re ≤ 1-PacketFixedWindowMoment.gap n :=
    primitive_remainder_real_le hi him
  have hRem := hWindowN P hP hPn F hFS (fun χ => primitiveZeros n χ \ near χ)
    hFrem hEx hM₂ hMlo (by exact_mod_cast hMh : (M : ℝ) ≤ ((n-h : ℕ) : ℝ))
    (by exact_mod_cast Nat.sub_le n h : ((n-h : ℕ) : ℝ) ≤ n) hhLo.1 hhLo.2 hhM hd hMd
  have hGood := hFourierN M h P hh hFit hP hM₄
    (by exact_mod_cast (hhM.trans (by have h := Nat.cast_nonneg (α := ℝ) M; linarith) : (h : ℝ) ≤ (M : ℝ)))
    hPM hM₁ hMd hhLo.1 hhLo.2 hhHi hPsqPow W hW₀ hWRadius F hFS hRem
  have hMain := hPrincipalN M h hh hFit hM₄ hMlo hhM hM₁ hMd hhLo.1 hhHi W hW₀ hWRadius
  have hPrimitiveEnergy :
      (∑ r ∈ Icc 1 P, ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter
        (fun ψ => ψ.IsPrimitive), bandEnergy (corr r ψ) W) ≤ (E+D)*(n : ℝ)/L^10 := by
    rw [sum_primitive_by_principal hP]
    change bandEnergy (corr 1 1) W + ∑ χ ∈ F, bandEnergy (corr χ.modulus χ.character) W ≤ _
    have hMain' : bandEnergy (corr 1 1) W ≤ E*(n : ℝ)/L^10 := by
      simp_rw [bandEnergy, corr, correctedProfile_principal]
      exact hMain
    have hGood' : (∑ χ ∈ F, bandEnergy (corr χ.modulus χ.character) W) ≤ D*(n : ℝ)/L^10 := by
      have he :
          (∑ χ ∈ F, bandEnergy (corr χ.modulus χ.character) W) =
            ∑ χ ∈ F, ∫ t in (-W)..W, ‖correctedFourier M n d (near χ) (V1 χ).zeros (Vl χ) t‖^2 := by
        apply sum_congr rfl
        intro χ hχ
        simp_rw [bandEnergy, corr, correctedProfile_on_family M n d F near χ hχ]
      rw [he]
      exact hGood
    exact (add_le_add hMain' hGood').trans_eq (by ring)
  have hSupp (q : ℕ) (hq : q ∈ Q) (a : ℕ) (_ : a ∈ closedNumerators q)
      (t : ℝ) (ht : t ∈ shortCell n q a) : |t-(a : ℝ)/q| ≤ W :=
    shortCell_support_in_band hn hq ht
  have hCoeff := band_modulusCost_bounds hn₂ k
  have hCorr := primitive_residual_energy_le P Q hQsub (shortCell n) W hW₀
    (shortCell_measurable n) hSupp corr (correctedProfile_continuous M n d F near)
  have hCorr8 : maskedEnergy Q (shortCell n) (fun q a => arcProfile q a corr) ≤
      (8*(E+D))*(n : ℝ)/L^8 := by
    apply hCorr.trans
    calc
      _ ≤ (2*modulusCost P)*((E+D)*(n : ℝ)/L^10) :=
        mul_le_mul_of_nonneg_left hPrimitiveEnergy (by have := hCoeff.1; positivity)
      _ ≤ (2*(4*L^2))*((E+D)*(n : ℝ)/L^10) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCoeff.2 (by norm_num))
          (by positivity)
      _ = _ := by field_simp [(zero_lt_one.trans_le hL).ne'] <;> ring
  have hPacket (q : ℕ) (_ : q ∈ Q) (a : ℕ) (_ : a ∈ closedNumerators q) :
      shortCell n q a ⊆ strictPacket (PacketFixedWindowPhysical.packetLength n) :=
    fun _ ht => shortCell_strict ht
  have hCount : ((F.sigma near).card : ℝ) ≤ J*(1+Real.log (n : ℝ))^p := by
    rw [Finset.card_sigma, Nat.cast_sum]
    exact hNearCountN P hP hPn F hFS
  have hNear := nearProfile_physical_band_energy_le M n P p B Q hQsub hn hPsq d W J hd hM₁
    hW₀ hWHalf hJ.le le_rfl (shortCell n) (shortCell_measurable n) hSupp hPacket F near
    (fun χ hχ => (hFS χ hχ).trans hPcap)
    (fun χ _ i hi => let H := mem_primitiveNear.mp hi; ⟨H.2.2, H.2.1⟩)
    hCount hNoN
  have hTotal := primitiveProfile_physical_band_energy_le M n d F near Q (shortCell n)
    (shortCell_measurable n) _ _ hCorr8 hNear
  apply hTotal.trans
  calc
    _ = (2*(8*(E+D)+K))*(n : ℝ)/L^8 := by change 2*(_ + K*(n : ℝ)/L^8) = _; ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (pow_pos (zero_lt_one.trans_le hL) _)
      (pow_le_pow_right₀ hL (by decide : (4 : ℕ) ≤ 8))

set_option maxHeartbeats 2500000 in
theorem eventually_verified_frozen_short :
    ∀ᶠ n : ℕ in atTop, ∀ y : ℝ,
      y * (∫ t in (0 : ℝ)..1, (shortBand n y (frozenLongPrime n)).indicator (fun _ => (1 : ℝ)) t) ≤
        (n : ℝ) / (3200000 * (1 + Real.log (n : ℝ))^2) := by
  obtain ⟨C, hC, hBand⟩ := eventually_exact_primitive_band_masks
  exact eventually_frozen_short_band (band_energy_to_exact_residual C hC hBand)

end PacketFixedWindowAssembly

end
section

open Finset MeasureTheory
open scoped BigOperators Interval

set_option maxHeartbeats 2500000 in
theorem Conjectures.Cuts.Task16fcfe953a52d1cc8a80bda7 : (have x1 : ℕ → ℕ := fun (x1 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x1 / (2 : ℕ)); have x2 : ℕ → (ℕ → ℝ) → Set ℝ := fun (x2 : ℕ) (x3 : ℕ → ℝ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ), (1 : ℕ) ≤ x5 ∧ x5 ≤ x2 ∧ x6 ≤ x5 ∧ x6.Coprime x5 ∧ |x4 - (↑x6 : ℝ) / (↑x5 : ℝ)| ≤ x3 x5}; have x3 : ℕ → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℝ) =>   have x5 : ℕ := ⌊(↑x3 : ℝ) ^ (1 / 16 : ℝ)⌋₊;   ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), (↑(∑ x7 ∈ x6.divisors with x5 < x7 ∧ x5 < x6 / x7, (∑ x8 ∈ x7.divisors with x5 < x8, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x8) : ℝ)) * if Nat.Prime (x6 / x7) ∧ x3.sqrt < x6 / x7 then Real.log (↑(x6 / x7) : ℝ) else (0 : ℝ)) : ℂ) * Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑x6 : ℝ) * x4)) : ℂ) * Complex.I); ∃ (x4 : ℕ),   ∀ x5 ≥ x4,     Even x5 →       ∀ (x8 : ℕ),         (2601 : ℕ) * x1 x5 < (10000 : ℕ) * x8 →           have x10 : ℝ := (2 : ℝ) ^ x8 * ((↑x5 : ℝ) * ((1 : ℝ) + Real.log (↑x5 : ℝ)) ^ (4 : ℕ));           x10 < (↑x5 : ℝ) ^ (1601 / 1000 : ℝ) →             have x12 : ℕ := Max.max (Nat.log (2 : ℕ) (x5 + (2 : ℕ)) ^ (4 : ℕ)) ⌊(↑x5 : ℝ) ^ (2 / 5 : ℝ)⌋₊;             x10 * ∫ (x13 : ℝ) in (0 : ℝ)..(1 : ℝ), ((({x14 : ℝ | (1 / 2 : ℝ) < (∑ x15 ∈ Finset.range (x1 x5), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x15 + (1 : ℕ)) * x14)) / (↑(x1 x5) : ℝ) ∧ x10 / (2 : ℝ) < ‖x3 x5 x14‖ ^ (2 : ℕ) ∧ ‖x3 x5 x14‖ ^ (2 : ℕ) ≤ (4 : ℝ) * x10} \ x2 x12 fun (x14 : ℕ) => (↑x12 : ℝ) / ((↑x14 : ℝ) * (↑x5 : ℝ))) \ x2 ⌊(↑x5 : ℝ) ^ (829 / 2000 : ℝ)⌋₊ fun (x14 : ℕ) => (↑⌊Min.min ((↑x5 : ℝ) ^ (499 / 1000 : ℝ)) ((↑x5 : ℝ) ^ (829 / 1000 : ℝ) / (↑x14 : ℝ))⌋₊ : ℝ) / ((↑x14 : ℝ) * (↑x5 : ℝ))) ∩ x2 ⌊(↑x5 : ℝ) ^ (3 / 10 : ℝ)⌋₊ fun (x14 : ℕ) => (1 : ℝ) / ((30 : ℝ) * Max.max ((↑x5 : ℝ) ^ (7 / 20 : ℝ)) ((↑x5 : ℝ) ^ (1 / 5 : ℝ) * (↑x14 : ℝ) ^ (2 : ℕ)))).indicator (fun (x14 : ℝ) => (1 : ℝ)) x13 ≤ (↑x5 : ℝ) / ((3200000 : ℝ) * ((1 : ℝ) + Real.log (↑x5 : ℝ)) ^ (2 : ℕ))) := by
  have hShort := PacketFixedWindowPole.eventually_compact_short_band PacketFixedWindowAssembly.eventually_verified_frozen_short
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hShort
  refine ⟨N, ?_⟩
  intro n hn _ j _
  dsimp only
  intro _
  exact hN n hn (PacketFixedWindowPole.frozenLevel n j)

end
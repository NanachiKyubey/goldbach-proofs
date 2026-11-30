import Mathlib

open Finset

namespace PacketExteriorScalarProfile

noncomputable section

def saving : ℝ := 1 / 10000

private theorem card_le_of_positive_indices_le {S : Finset ℕ} {T : ℝ} (hT : 0 ≤ T)
    (hS : ∀ q ∈ S, 1 ≤ q ∧ (q : ℝ) ≤ T) : (S.card : ℝ) ≤ T := by
  have hsub : S ⊆ Icc 1 ⌊T⌋₊ := by
    intro q hq
    exact mem_Icc.mpr ⟨(hS q hq).1, (Nat.le_floor_iff hT).mpr (hS q hq).2⟩
  have hcard : S.card ≤ ⌊T⌋₊ := by
    simpa [Nat.card_Icc] using card_le_card hsub
  exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le hT)

private theorem sum_indices_le_square {S : Finset ℕ} {T : ℝ} (hT : 0 ≤ T)
    (hS : ∀ q ∈ S, 1 ≤ q ∧ (q : ℝ) ≤ T) : ∑ q ∈ S, (q : ℝ) ≤ T^2 := by
  calc
    _ ≤ ∑ _q ∈ S, T := sum_le_sum fun q hq => (hS q hq).2
    _ = (S.card : ℝ)*T := by rw [sum_const, nsmul_eq_mul]
    _ ≤ T^2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (card_le_of_positive_indices_le hT hS) hT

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

/-- Sum the center counts in the small, intermediate and large denominator ranges. -/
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

/-- Sum the aligned center weights, retaining the contribution of the two grid endpoints. -/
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

/-- The half-open cell of width `1 / q` centered at `a / q`. -/
noncomputable def centerCell (q a : ℕ) : Set ℝ :=
  Set.Ioc (((a : ℝ) - 1 / 2) / (q : ℝ)) (((a : ℝ) + 1 / 2) / (q : ℝ))

theorem centerCell_disjoint_of_lt {q a b : ℕ} (hq : 0 < q) (hab : a < b) :
    Disjoint (centerCell q a) (centerCell q b) := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have habR : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hab
  have hbounds : (a : ℝ) + 1 / 2 ≤ (b : ℝ) - 1 / 2 := by linarith only [habR]
  unfold centerCell
  exact Set.Ioc_disjoint_Ioc_of_le ((div_le_div_iff_of_pos_right hqR).mpr hbounds)

theorem centerCell_volume (q a : ℕ) :
    volume (centerCell q a) = ENNReal.ofReal (1 / (q : ℝ)) := by
  have h : (a : ℝ) + 1 / 2 - ((a : ℝ) - 1 / 2) = 1 := by ring
  rw [centerCell, Real.volume_Ioc, ← sub_div, h]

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

theorem card_div_le_volume {q : ℕ} (hq : 0 < q) (s : Finset ℕ) {E : Set ℝ}
    (hcover : ∀ a ∈ s, centerCell q a ⊆ E) :
    ENNReal.ofReal ((s.card : ℝ) / (q : ℝ)) ≤ volume E := by
  rw [← volume_biUnion_centerCell hq s]
  exact measure_mono <| Set.iUnion_subset fun a => Set.iUnion_subset fun ha => hcover a ha

theorem card_div_le_volumeReal {q : ℕ} (hq : 0 < q) (s : Finset ℕ) {E : Set ℝ}
    (hE : E ⊆ Set.Icc (0 : ℝ) 1)
    (hcover : ∀ a ∈ s, centerCell q a ⊆ E) :
    (s.card : ℝ) / (q : ℝ) ≤ volume.real E := by
  have hfinite : volume E ≠ ∞ :=
    measure_ne_top_of_subset hE (by simp [Real.volume_Icc])
  have hbound := ENNReal.toReal_mono hfinite (card_div_le_volume hq s hcover)
  rw [ENNReal.toReal_ofReal (div_nonneg (Nat.cast_nonneg s.card) (Nat.cast_nonneg q))] at hbound
  exact hbound

/-- The two endpoint numerators can be retained without any covering condition on their cells. -/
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

/-- The sum over the first `m` packet frequencies `2, 4, …, 2^m`. -/
noncomputable def dyadicCosineSum (m : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)

private theorem sum_dyadic_frequency_le (m : ℕ) :
    (∑ j ∈ Finset.range m, (2 : ℝ) ^ (j + 1)) ≤ 2 * (2 : ℝ)^m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ]
    calc
      _ ≤ 2 * (2 : ℝ)^m + (2 : ℝ)^(m + 1) := add_le_add ih le_rfl
      _ = _ := by rw [pow_succ]; ring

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

/-- A strict superlevel set for the dyadic cosine sum on the unit interval. -/
def packetTailRegion (m : ℕ) (level : ℝ) : Set ℝ :=
  Set.Icc (0 : ℝ) 1 ∩ {x | level < dyadicCosineSum m x}

/-- Every interior numerator has a point above the full packet threshold in
the closed interval of radius `1 / (2 * q)` around its center. -/
def ResonantCenterWitnesses (L q : ℕ) (s : Finset ℕ) : Prop :=
  ∀ a ∈ s, 0 < a → a < q → ∃ y : ℝ,
    |y - (a : ℝ) / (q : ℝ)| ≤ 1 / (2 * (q : ℝ)) ∧
      (L : ℝ) / 2 < dyadicCosineSum L y

private theorem half_div (q : ℕ) :
    (1 / 2 : ℝ) / (q : ℝ) = 1 / (2 * (q : ℝ)) := by
  by_cases hq : (q : ℝ) = 0
  · simp [hq]
  · field_simp [hq]

private theorem add_half_inverse (q : ℕ) (hq : (0 : ℝ) < q) :
    (1 : ℝ) / (2 * (q : ℝ)) + 1 / (2 * (q : ℝ)) = 1 / (q : ℝ) := by
  rw [← add_div]
  field_simp [hq.ne']
  norm_num

theorem centerCell_subset_unitInterval {q a : ℕ} (ha : 0 < a) (haq : a < q) :
    centerCell q a ⊆ Set.Icc (0 : ℝ) 1 := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (ha.trans haq)
  have hal : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hau : (a : ℝ) + 1 ≤ q := by exact_mod_cast Nat.succ_le_of_lt haq
  intro x hx
  change (((a : ℝ) - 1 / 2) / q < x) ∧ (x ≤ ((a : ℝ) + 1 / 2) / q) at hx
  refine ⟨(div_nonneg (by linarith only [hal]) hq.le).trans hx.1.le, hx.2.trans ?_⟩
  exact (div_le_iff₀ hq).mpr (by linarith only [hau])

theorem centerCell_abs_sub_center_le {q a : ℕ} {x : ℝ} (hx : x ∈ centerCell q a) :
    |x - (a : ℝ) / (q : ℝ)| ≤ 1 / (2 * (q : ℝ)) := by
  simp only [centerCell, Set.mem_Ioc, sub_div, add_div, half_div] at hx
  exact abs_le.mpr ⟨by linarith only [hx.1], by linarith only [hx.2]⟩

theorem abs_sub_le_of_centerCell_and_witness {q a : ℕ} (hq : 0 < q) {x y : ℝ}
    (hx : x ∈ centerCell q a) (hy : |y - (a : ℝ) / (q : ℝ)| ≤ 1 / (2 * (q : ℝ))) :
    |x - y| ≤ 1 / (q : ℝ) := by
  calc
    |x - y| ≤ |x - (a : ℝ) / (q : ℝ)| + |(a : ℝ) / (q : ℝ) - y| := abs_sub_le _ _ _
    _ ≤ 1 / (2 * (q : ℝ)) + 1 / (2 * (q : ℝ)) := by
      exact add_le_add (centerCell_abs_sub_center_le hx) (by simpa only [abs_sub_comm] using hy)
    _ = _ := add_half_inverse q (Nat.cast_pos.mpr hq)

/-- For an interior center and a witness in the unit interval, the integer shift
in the circular-distance inequality must vanish. -/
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

theorem resonantCenterWitnesses_of_periodic_ball {L q : ℕ} {s : Finset ℕ}
    (h : ∀ a ∈ s, 0 < a → a < q → ∃ y ∈ Set.Icc (0 : ℝ) 1,
      (∃ k : ℤ, |y - (a : ℝ) / (q : ℝ) - (k : ℝ)| ≤ 1 / (2 * (q : ℝ))) ∧
      (L : ℝ) / 2 < dyadicCosineSum L y) : ResonantCenterWitnesses L q s := by
  intro a hs ha haq
  obtain ⟨y, hy, hball, hw⟩ := h a hs ha haq
  exact ⟨y, abs_sub_center_le_of_periodic_ball ha haq hy hball, hw⟩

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

theorem packetTailRegion_subset {m : ℕ} {c d : ℝ} (h : c ≤ d) :
    packetTailRegion m d ⊆ packetTailRegion m c :=
  fun _ ⟨hx, hx'⟩ => ⟨hx, h.trans_lt hx'⟩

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

def packetLength (n : ℕ) : ℕ := max 1 (Nat.log 2 n / 2)

def earlyGridExponent : ℝ := (15 / 56 : ℝ) / (2048 * Real.log 2)

theorem earlyGridExponent_pos : 0 < earlyGridExponent := by
  unfold earlyGridExponent
  exact div_pos (by norm_num) (mul_pos (by norm_num) (Real.log_pos (by norm_num)))

private theorem log_nat_lt_succ_logTwo {q : ℕ} (hq : 0 < q) :
    Real.log (q : ℝ) < ((Nat.log 2 q : ℝ) + 1) * Real.log 2 := by
  have hlt : (q : ℝ) < (2 : ℝ)^(Nat.log 2 q + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) q
  simpa only [Real.log_pow, Nat.cast_add, Nat.cast_one] using
    Real.log_lt_log (Nat.cast_pos.mpr hq) hlt

private theorem two_mul_packetLength_le_logTwo {n : ℕ} (hn : 4 ≤ n) :
    2 * packetLength n ≤ Nat.log 2 n := by
  have hnLog : 2 ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2^2 ≤ n from hn)
  have hdiv : 1 ≤ Nat.log 2 n / 2 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < (2 : ℕ))).mpr (by simpa using hnLog)
  rw [packetLength, max_eq_right hdiv]
  have heq := Nat.div_add_mod (Nat.log 2 n) 2
  omega

theorem twice_packetLength_mul_logTwo_le_log {n : ℕ} (hn : 4 ≤ n) :
    2 * (packetLength n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
  have hn0 : n ≠ 0 := by omega
  have hpow : (2 : ℝ)^(2 * packetLength n) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_le_of_le_log hn0 (two_mul_packetLength_le_logTwo hn)
  simpa only [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] using
    Real.log_le_log (by positivity : 0 < (2 : ℝ)^(2 * packetLength n)) hpow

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

private theorem early_log_bound {n q : ℕ} (hn : 0 < n) (hq : 0 < q)
    (hcap : (n : ℝ)^(15/56 : ℝ) ≤ (q : ℝ)) :
    (15/56 : ℝ) * Real.log (n : ℝ) ≤ ((Nat.log 2 q : ℝ) + 1) * Real.log 2 := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hnR _) hcap
  rw [Real.log_rpow hnR] at hlog
  exact hlog.trans (log_nat_lt_succ_logTwo hq).le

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

private theorem late_exponential_le {n : ℕ} (hn : 0 < n) :
    Real.exp (-(13/50 : ℝ) * (packetLength n : ℝ) * Real.log 2) ≤
      Real.exp ((13/50 : ℝ) * Real.log 2) * (n : ℝ)^(-(13/100 : ℝ)) := by
  rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr hn), ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith only [log_le_twice_succ_packetLength_mul_logTwo hn])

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
private noncomputable def parsevalPhase (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

private theorem frontierDeepParseval :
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



open MeasureTheory Filter
open scoped Topology

private def frontierArc (n bound width : ℕ) : Set ℝ :=
  {t | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ bound ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |t - (a : ℝ) / q| ≤ (width : ℝ) / ((q : ℝ) * n)}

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

theorem goldbach_geometric_sum_le_inv_twice_round_distance (θ : ℝ) (K : ℕ)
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

noncomputable def goldbach_round_tail (δ x : ℝ) : ℝ :=
  if δ ≤ |x - (round x : ℝ)| then 1 / |x - (round x : ℝ)| ^ 2 else 0

theorem goldbach_round_tail_periodic (δ : ℝ) : Function.Periodic (goldbach_round_tail δ) 1 := by
  intro x
  simp only [goldbach_round_tail, round_add_one, Int.cast_add, Int.cast_one, add_sub_add_right_eq_sub]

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

theorem goldbach_positive_exponential_prefix_norm (θ : ℝ) (K : ℕ) :
    ‖∑ j ∈ Finset.Icc 1 K, Complex.exp (((2 * Real.pi * (j : ℝ) * θ : ℝ) : ℂ) *
        Complex.I)‖ =
      ‖∑ j ∈ Finset.range K, Complex.exp (((2 * Real.pi * (j : ℝ) * θ : ℝ) : ℂ) *
        Complex.I)‖ := by
  rw [goldbach_sum_Icc_one_eq_shifted_range]
  exact goldbach_exponential_shifted_range_norm θ K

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
    have hgeo := goldbach_geometric_sum_le_inv_twice_round_distance ((m : ℝ)*t) K hpos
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
      (by positivity) (fun n _ => goldbach_geometric_sum_le_inv_twice_round_distance ((m : ℝ)*t) n hpos)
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

noncomputable def low (U : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun m => if m ≤ U then f m else 0, by simp⟩

noncomputable def high (U : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun m => if U < m then f m else 0, by simp⟩

private theorem low_add_high (U : ℕ) (f : ArithmeticFunction ℝ) :
    low U f + high U f = f := by
  ext m
  change (if m ≤ U then f m else 0) + (if U < m then f m else 0) = f m
  by_cases h : m ≤ U
  · simp [h, not_lt_of_ge h]
  · simp [h, lt_of_not_ge h]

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

noncomputable def exponentialSum (n : ℕ) (w : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (n+1), (w k : ℂ) * Complex.exp (((2*Real.pi*((k:ℝ)*t):ℝ):ℂ)*Complex.I)

theorem exponentialSum_continuous (n : ℕ) (w : ℕ → ℝ) : Continuous (exponentialSum n w) := by
  unfold exponentialSum
  fun_prop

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


private noncomputable def frontierTypeIExpSum (n : ℕ) (w : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), (w k : ℂ) * parsevalPhase ((k : ℝ) * t)

private noncomputable def frontierTypeIShortMangoldt (U k : ℕ) : ℝ :=
  if k ≤ U then ArithmeticFunction.vonMangoldt k else 0

private theorem frontierTypeIMangoldtSqLe {n k : ℕ} (hk : k ≤ n) :
    (ArithmeticFunction.vonMangoldt k) ^ 2 ≤ Real.log (n : ℝ) ^ 2 := by
  have hlog : Real.log (k : ℝ) ≤ Real.log (n : ℝ) := by
    by_cases hk0 : k = 0
    · simpa [hk0] using Real.log_natCast_nonneg n
    · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hk0) (by exact_mod_cast hk)
  exact pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg
    (ArithmeticFunction.vonMangoldt_le_log.trans hlog) _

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

private theorem frontierTypeIMaskedEnergyLe (s : Set ℝ) (hs : MeasurableSet s)
    (n : ℕ) (w : ℕ → ℝ) :
    (∫ t in (0 : ℝ)..1, s.indicator (fun x => ‖frontierTypeIExpSum n w x‖ ^ 2) t) ≤
      ∫ t in (0 : ℝ)..1, ‖frontierTypeIExpSum n w t‖ ^ 2 := by
  let f : ℝ → ℝ := fun t => ‖frontierTypeIExpSum n w t‖ ^ 2
  have hf : Continuous f := by
    dsimp only [f, frontierTypeIExpSum, parsevalPhase]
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

/-- Count signed nonzero right-hand sides and bounded arguments in a linear congruence.
For every right-hand side, the arguments lie in one class modulo `d / gcd a d`.
The bound also applies to `a = 0`. -/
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

noncomputable def gridInterval (d a : ℕ) (u : ℝ) : Set ℝ :=
  Set.Icc ((a : ℝ)/d - u/d) ((a : ℝ)/d + u/d)

noncomputable def intersection (d e : ℕ) (u v : ℝ) (R : Set ℝ) (p : ℕ × ℕ) : Set ℝ :=
  (R ∩ gridInterval d p.1 u) ∩ gridInterval e p.2 v

noncomputable def pairs (d e : ℕ) (u v : ℝ) (R : Set ℝ) : Finset (ℕ × ℕ) := by
  classical
  exact ((range (d+1)) ×ˢ (range (e+1))).filter fun p =>
    (intersection d e u v R p).Nonempty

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

/-- Every pair retained by the actual masked intersection satisfies the
corresponding bound on the distance between its centers. -/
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

/-- The signed numerator of the difference of two grid centers is bounded
by the sum of their scaled radii. The gcd can be supplied as any common divisor. -/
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

/-- The weighted overlap integral reduces to a finite count of actual
grid pairs. The hypotheses remain valid after intersecting the mask with
any additional measurable set. -/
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

/-- The common bound on the intersection lengths for all e in a dyadic
block B/2 < e ≤ B, after dividing by the two thresholds. -/
theorem weighted_dyadic_block {d B u v g : ℝ}
    (hd : 0 < d) (hB : 0 < B) (hu : 0 < u) (hv : 0 < v) (hg : 0 < g) :
    ((u*B+v*d)/g) * (2 * min (u/d) (2*v/B) / (u*v)) ≤ 6/g := by
  have h := weighted_intersection (e := B/2) hd (by positivity) hB hu hv hg le_rfl
  rw [show v/(B/2) = 2*v/B by field_simp <;> ring] at h
  calc
    _ = 2 * (((u*B+v*d)/g) * (min (u/d) (2*v/B) / (u*v))) := by ring
    _ ≤ 2 * (3/g) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by ring

noncomputable def window (d : ℕ) (u : ℝ) : Set ℝ :=
  ⋃ a ∈ range (d+1), gridInterval d a u

theorem window_measurable (d : ℕ) (u : ℝ) : MeasurableSet (window d u) := by
  exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun _ => measurableSet_Icc

theorem round_mem_window {d : ℕ} (hd : 0 < d) {t u : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hu : |(d:ℝ)*t - (round ((d:ℝ)*t):ℝ)| ≤ u) :
    t ∈ window d u := by
  obtain ⟨a,ha,hnear⟩ := grid_cover hd ht hu
  exact Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨ha,hnear⟩⟩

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

/-- Equal centers on two grids have a unique common index on the gcd
grid, including the centers at either endpoint. -/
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

/-- An aligned center with integer numerator inherits the exterior distance
bound at the unreduced denominator. The numerator can include any integer
translate of the rational center. -/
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

/-- The normalized contribution of a common-center overlap with denominator
g at most P. The steps are g*d and g*e. -/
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

/-- The aligned factor obtained from the natural truncation at step g*e. -/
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

/-- For a fixed larger-grid center and gcd, apply the signed congruence
count to all smaller denominators in a dyadic block. The factor 36/g
includes the normalized length of an intersection. -/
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

/-- The weighted count for actual pairs of grid cells with fixed first
center a/d, distinct rational centers, and second denominator e in a
dyadic block of upper endpoint B. -/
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

noncomputable def selectedCenters (d : ℕ) (R : Set ℝ) : Finset ℕ := by
  classical
  exact (range (d+1)).filter fun a =>
    (R ∩ PacketGridOverlap.gridInterval d a (1/2)).Nonempty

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

noncomputable def nonalignedPairs (d g a B : ℕ) (u v : ℝ) (R : Set ℝ) :
    Finset (ℕ × ℕ) := by
  classical
  exact ((range (B+1)) ×ˢ (range (B+1))).filter fun p =>
    0 < p.1 ∧ p.1 ≤ d ∧ B ≤ 2*p.1 ∧ p.1.gcd d = g ∧
    (a,p.2) ∈ PacketGridOverlap.pairs d p.1 u v R ∧
    a*p.1 ≠ p.2*d

/-- Inside a dyadic block of second denominators and for one fixed
resonant center and common divisor, the sum of all actual distinct-center
overlaps, after normalization by the thresholds, is at most 36/g. -/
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

noncomputable def allNonaligned (d a : ℕ) (u v : ℝ) (R : Set ℝ) :
    Finset (ℕ × ℕ) := by
  classical
  exact ((range (d+1)) ×ˢ (range (d+1))).filter fun p =>
    0 < p.1 ∧ (a,p.2) ∈ PacketGridOverlap.pairs d p.1 u v R ∧ a*p.1 ≠ p.2*d

/-- Summing over the smaller step by its dyadic block and its gcd with d
gives a logarithmic loss for each fixed retained center a/d. -/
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

/-- Summing by gcd and enlarging each normalized fiber to a square
of divisors costs at most the square of one harmonic sum. -/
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

noncomputable def radius (j : ℕ) : ℝ := 1 / (2:ℝ)^j

theorem radius_le_half {j : ℕ} (hj : 1 ≤ j) : radius j ≤ 1/2 := by
  unfold radius
  apply one_div_le_one_div_of_le (by norm_num)
  simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj)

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

/-- Finite dyadic majorant for the truncated reciprocal distance. -/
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

noncomputable def progression (d start length : ℕ) (t : ℝ) : ℂ :=
  ∑ j ∈ range length,
    Complex.exp (((2*Real.pi*((start:ℝ)+(j:ℝ))*((d:ℝ)*t):ℝ):ℂ)*Complex.I)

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

/-- The dyadic majorant for a translated geometric progression of length
at most n/d. -/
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
    exact (goldbach_geometric_sum_le_inv_twice_round_distance ((d:ℝ)*t) length hpos).trans
      (one_div_le_one_div_of_le hpos (by linarith only [hpos]))

end PacketDyadicKernel
end

section

open Finset MeasureTheory
open scoped ENNReal

namespace PacketMaskedAligned

noncomputable def alignedPairs (d e : ℕ) (u v : ℝ) (R : Set ℝ) : Finset (ℕ × ℕ) :=
  (PacketGridOverlap.pairs d e u v R).filter fun p => p.1*e = p.2*d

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

/-- An actual aligned pair contributes its ordinary reciprocal kernel
factor after normalization by the two thresholds. -/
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

noncomputable def windowTerm (p : Σ _ : ℕ, ℕ) (t : ℝ) : ℝ :=
  (PacketGridOverlap.window p.1 (PacketDyadicKernel.radius p.2)).indicator
    (fun _ => (1:ℝ)) t / PacketDyadicKernel.radius p.2

def indices (n D : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.Icc 1 D).sigma fun d => Finset.Icc 1 (Nat.log 2 (n/d))

noncomputable def pairSet (R : Set ℝ) (p q : Σ _ : ℕ, ℕ) : Set ℝ :=
  (R ∩ PacketGridOverlap.window p.1 (PacketDyadicKernel.radius p.2)) ∩
    PacketGridOverlap.window q.1 (PacketDyadicKernel.radius q.2)

noncomputable def pairTerm (R : Set ℝ) (p q : Σ _ : ℕ, ℕ) (t : ℝ) : ℝ :=
  (pairSet R p q).indicator (fun _ => (1:ℝ)) t /
    (PacketDyadicKernel.radius p.2 * PacketDyadicKernel.radius q.2)

private theorem windowTerm_nonneg (p : Σ _ : ℕ, ℕ) (t : ℝ) :
    0 ≤ windowTerm p t :=
  div_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) t)
    (by unfold PacketDyadicKernel.radius; positivity)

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

private theorem pairTerm_eq (R : Set ℝ) (p q : Σ _ : ℕ, ℕ) (t : ℝ) :
    pairTerm R p q t = R.indicator (fun x => windowTerm p x * windowTerm q x) t := by
  by_cases hR : t ∈ R
  · by_cases hp : t ∈ PacketGridOverlap.window p.1 (PacketDyadicKernel.radius p.2)
    · by_cases hq : t ∈ PacketGridOverlap.window q.1 (PacketDyadicKernel.radius q.2)
      · simp [pairTerm,pairSet,windowTerm,hR,hp,hq,div_mul_div_comm]
      · simp [pairTerm,pairSet,windowTerm,hR,hp,hq]
    · simp [pairTerm,pairSet,windowTerm,hR,hp]
  · simp [pairTerm,pairSet,windowTerm,hR]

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

private theorem pointwise_sum_integrable {α : Type*} (F : Finset α) {f : α → ℝ → ℝ}
    (hf : ∀ a ∈ F, IntervalIntegrable (f a) volume 0 1) :
    IntervalIntegrable (fun t => ∑ a ∈ F, f a t) volume 0 1 := by
  have hEq : (fun t => ∑ a ∈ F, f a t) = ∑ a ∈ F, f a := by
    funext t
    rw [Finset.sum_apply]
  rw [hEq]
  exact IntervalIntegrable.sum F hf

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

/-- The squared norm of a progression mixture on any measurable mask
is controlled by the sum of normalized grid-overlap volumes. -/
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

noncomputable def cellCost (R : Set ℝ) (p q : Σ _ : ℕ, ℕ) : ℝ :=
  ∑ centers ∈ PacketGridOverlap.pairs p.1 q.1
      (PacketDyadicKernel.radius p.2) (PacketDyadicKernel.radius q.2) (R ∩ Set.Ioc (0:ℝ) 1),
    volume.real (PacketGridOverlap.intersection p.1 q.1
      (PacketDyadicKernel.radius p.2) (PacketDyadicKernel.radius q.2) (R ∩ Set.Ioc (0:ℝ) 1) centers) /
      (PacketDyadicKernel.radius p.2 * PacketDyadicKernel.radius q.2)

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

/-- The masked progression energy reduces to the sum over actual retained
grid-cell pairs, with explicit reciprocal threshold weights. -/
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

noncomputable def distinctPairs (d e : ℕ) (u v : ℝ) (R : Set ℝ) : Finset (ℕ × ℕ) :=
  (PacketGridOverlap.pairs d e u v R).filter fun p => p.1*e ≠ p.2*d

/-- Sum all distinct-center overlaps at a fixed larger step. Each source
pair is assigned to its retained center on the larger grid. -/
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

noncomputable def count (R : Set ℝ) (d : ℕ) : ℝ :=
  ((PacketMaskedBlock.selectedCenters d R).card : ℝ)

noncomputable def overlapMass (d e : ℕ) (u v : ℝ) (R : Set ℝ) (p : ℕ × ℕ) : ℝ :=
  volume.real (PacketGridOverlap.intersection d e u v R p) / (u*v)

noncomputable def alignedStep (d e : ℕ) (u v : ℝ) (R : Set ℝ) : ℝ :=
  ∑ p ∈ PacketMaskedAligned.alignedPairs d e u v R, overlapMass d e u v R p

noncomputable def distinctStep (d e : ℕ) (u v : ℝ) (R : Set ℝ) : ℝ :=
  ∑ p ∈ PacketMaskedStep.distinctPairs d e u v R, overlapMass d e u v R p

private theorem overlapMass_nonneg {d e : ℕ} {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (R : Set ℝ) (p : ℕ × ℕ) : 0 ≤ overlapMass d e u v R p :=
  div_nonneg ENNReal.toReal_nonneg (mul_nonneg hu hv)

private theorem alignedStep_nonneg {d e : ℕ} {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (R : Set ℝ) : 0 ≤ alignedStep d e u v R :=
  sum_nonneg (fun p _ => overlapMass_nonneg hu hv R p)

private theorem distinctStep_nonneg {d e : ℕ} {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (R : Set ℝ) : 0 ≤ distinctStep d e u v R :=
  sum_nonneg (fun p _ => overlapMass_nonneg hu hv R p)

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

noncomputable def alignedWeight (n P : ℕ) (R : Set ℝ) (g : ℕ) : ℝ :=
  count R g * (2*(n:ℝ)) / ((g:ℝ)*((max P g:ℕ):ℝ))

theorem alignedWeight_nonneg (n P : ℕ) (R : Set ℝ) (g : ℕ) :
    0 ≤ alignedWeight n P R g := by unfold alignedWeight count; positivity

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

private noncomputable def windowMass (R : Set ℝ) (p q : Σ _ : ℕ, ℕ) : ℝ :=
  volume.real (PacketMixtureBridge.pairSet R p q ∩ Set.Ioc (0:ℝ) 1) /
    (PacketDyadicKernel.radius p.2 * PacketDyadicKernel.radius q.2)

private theorem windowMass_nonneg (R : Set ℝ) (p q : Σ _ : ℕ, ℕ) :
    0 ≤ windowMass R p q :=
  div_nonneg ENNReal.toReal_nonneg (by unfold PacketDyadicKernel.radius; positivity)

private theorem windowMass_comm (R : Set ℝ) (p q : Σ _ : ℕ, ℕ) :
    windowMass R p q = windowMass R q p := by
  have hSet : PacketMixtureBridge.pairSet R p q = PacketMixtureBridge.pairSet R q p := by
    unfold PacketMixtureBridge.pairSet
    ext t
    simp only [Set.mem_inter_iff]
    tauto
  unfold windowMass
  rw [hSet,mul_comm]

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

def levels (n d : ℕ) : Finset ℕ := Finset.Icc 1 (Nat.log 2 (n/d))

private theorem levels_subset (n d : ℕ) : levels n d ⊆ Finset.Icc 1 (Nat.log 2 n) := by
  intro j hj
  have h := Finset.mem_Icc.mp hj
  exact Finset.mem_Icc.mpr ⟨h.1,h.2.trans (Nat.log_mono_right (Nat.div_le_self n d))⟩

private theorem levels_constant (n d : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    (∑ _j ∈ levels n d, z) ≤ (Nat.log 2 n:ℝ)*z := by
  calc
    _ ≤ ∑ _j ∈ Finset.Icc 1 (Nat.log 2 n), z :=
      sum_le_sum_of_subset_of_nonneg (levels_subset n d) (fun _ _ _ => hz)
    _ = _ := by simp [sum_const,nsmul_eq_mul,Nat.card_Icc]

private theorem radius_positive (j : ℕ) : 0 < PacketDyadicKernel.radius j := by
  unfold PacketDyadicKernel.radius
  positivity

private theorem indices_filter_le {n d D : ℕ} (hdD : d ≤ D) :
    (PacketMixtureBridge.indices n D).filter (fun q => q.1 ≤ d)
      = PacketMixtureBridge.indices n d := by
  ext q
  simp only [PacketMixtureBridge.indices,mem_filter,mem_sigma,Finset.mem_Icc]
  omega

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

noncomputable def distinctWeight (R : Set ℝ) (d : ℕ) : ℝ :=
  count R d * ∑ g ∈ d.divisors, ((Nat.log 2 d+1:ℕ):ℝ)*(36/(g:ℝ))

theorem distinctWeight_nonneg (R : Set ℝ) (d : ℕ) : 0 ≤ distinctWeight R d := by
  unfold distinctWeight count
  exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun g _ => by positivity)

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

/-- The finite masked energy bound in terms of retained center counts.
Its two sums involve only the grid cardinalities and scalar weights. -/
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
private theorem pairHalves (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ t in (0:ℝ)..1, f t) = ∫ t in (0:ℝ)..(1/2), f t + f (t+1/2) := by
  have hs : Continuous (fun t : ℝ => f (t+1/2)) := hf.comp (continuous_id.add continuous_const)
  rw [intervalIntegral.integral_add (hf.intervalIntegrable ..) (hs.intervalIntegrable ..),
    intervalIntegral.integral_comp_add_right]
  norm_num only [zero_add, show (1/2:ℝ)+1/2 = 1 by norm_num]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable ..) (hf.intervalIntegrable ..)).symm

private theorem scaleHalf (g : ℝ → ℝ) :
    (∫ t in (0:ℝ)..(1/2), g (2*t)) = (1/2) * ∫ t in (0:ℝ)..1, g t := by
  rw [intervalIntegral.integral_comp_mul_left g (by norm_num : (2:ℝ) ≠ 0)]
  norm_num

private theorem doublePeriod (g : ℝ → ℝ) (hc : Continuous g) (hp : Function.Periodic g 1) :
    (∫ t in (0:ℝ)..1, g (2*t)) = ∫ t in (0:ℝ)..1, g t := by
  have hd : Continuous (fun t : ℝ => g (2*t)) := hc.comp (continuous_const.mul continuous_id)
  rw [pairHalves _ hd]
  simp only [show ∀ t : ℝ, 2*(t+1/2) = 2*t+1 by intro t; ring, show ∀ y : ℝ, g (y+1) = g y from hp]
  rw [intervalIntegral.integral_add (hd.intervalIntegrable ..) (hd.intervalIntegrable ..), scaleHalf]
  ring

private def series (m : ℕ) (t : ℝ) := ∑ j ∈ Finset.range m, Real.cos (2*Real.pi*(2:ℝ)^j*t)
private def packet (m : ℕ) (t : ℝ) := ∑ j ∈ Finset.range m, Real.cos (2*Real.pi*(2:ℝ)^(j+1)*t)

private theorem periodSeries (m : ℕ) : Function.Periodic (series m) 1 := by
  intro t
  unfold series
  apply Finset.sum_congr rfl
  intro j _
  have heq : 2*Real.pi*(2:ℝ)^j*(t+1) = 2*Real.pi*(2:ℝ)^j*t + ((2^j:ℕ):ℝ)*(2*Real.pi) := by
    push_cast
    ring
  rw [heq, Real.cos_add_nat_mul_two_pi]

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

private def wave (t : ℝ) := cos (2*Real.pi*t)
private def parameter : ℝ := 13 / 20
private def d : ℝ := 1377 / 10000
private def c : ℝ := 1603 / 1000000
private def rate : ℝ := 14447 / 12500
private def ratio : ℝ := 1 / 90
private def coefficient (k : ℕ) : ℝ := parameter ^ k / (k.factorial : ℝ)

private theorem coefficient_nonneg (k : ℕ) : 0 ≤ coefficient k := by
  unfold coefficient parameter
  positivity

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

private theorem coefficient_geometric (k : ℕ) (hk : 5 ≤ k) (n : ℕ) :
    coefficient (k + 2*n) ≤ coefficient k * ratio^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show k+2*(n+1) = (k+2*n)+2 by omega, pow_succ, ← mul_assoc]
    exact (coefficient_step (k+2*n) (by omega)).trans
      (mul_le_mul_of_nonneg_right ih (by norm_num [ratio]))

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

private theorem squared_nonneg_le_one {z : ℝ} (hz : |z| ≤ 1) : z^2 ≤ 1 := by
  rw [← sq_abs]
  simpa only [one_pow] using (pow_le_pow_left₀ (abs_nonneg z) hz 2)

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

private theorem hyperbolic_comparison {z : ℝ} (hz : |z|≤1) :
    (1+c*(2*z^2-1))*Real.cosh (parameter*z)+d*(z*Real.sinh (parameter*z))
      ≤ rate*(1-d+c+(2*d-8*c)*z^2+8*c*(z^2)^2) := by
  have hpos : 0 ≤ 1+c*(2*z^2-1) := by
    nlinarith only [sq_nonneg z, show c=(1603/1000000:ℝ) by rfl]
  exact (add_le_add (mul_le_mul_of_nonneg_left (cosh_poly hz) hpos)
    (mul_le_mul_of_nonneg_left (z_sinh_poly hz) (by norm_num [d]))).trans
      (polynomial_comparison (sq_nonneg z) (squared_nonneg_le_one hz))

private def balance (t : ℝ) : ℝ := 1+d*wave t+c*wave (2*t)

private theorem wave_double (t : ℝ) : wave (2*t) = 2*(wave t)^2-1 := by
  unfold wave
  rw [show 2*Real.pi*(2*t)=2*(2*Real.pi*t) by ring, Real.cos_two_mul]

private theorem wave_half_shift (t : ℝ) : wave (t+1/2) = -wave t := by
  unfold wave
  rw [show 2*Real.pi*(t+1/2)=2*Real.pi*t+Real.pi by ring,Real.cos_add_pi]

private theorem balance_bound (t : ℝ) : 3/4 ≤ balance t ∧ balance t ≤ 3/2 := by
  have h1 : -1 ≤ wave t := Real.neg_one_le_cos _
  have h2 : wave t ≤ 1 := Real.cos_le_one _
  have h3 : -1 ≤ wave (2*t) := Real.neg_one_le_cos _
  have h4 : wave (2*t) ≤ 1 := Real.cos_le_one _
  dsimp [balance, d, c]
  constructor <;> linarith only [h1, h2, h3, h4]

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

private theorem rate_with_tilt : exp (-parameter/2)*rate ≤ (33403/40000:ℝ) := by
  have hex : (rate / (33403/40000:ℝ)) ≤ exp (parameter/2) := by
    apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num [parameter] : 0 ≤ parameter/2) 6)
    norm_num [Finset.sum_range_succ, Nat.factorial, parameter, rate]
  rw [show -parameter/2 = -(parameter/2) by ring, Real.exp_neg, ← div_eq_inv_mul]
  exact (div_le_iff₀ (Real.exp_pos _)).2
    (by simpa only [mul_comm] using (div_le_iff₀ (by norm_num : (0:ℝ)<33403/40000)).mp hex)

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

theorem half_tail (m : ℕ) :
    (∫ t in (0:ℝ)..1,
      if (m:ℝ)/2 < ∑ j ∈ Finset.range m, Real.cos (2*Real.pi*(2:ℝ)^(j+1)*t)
      then (1:ℝ) else 0) ≤ 2*(33403/40000:ℝ)^m :=
  tail m


private def length (n : ℕ) : ℕ := max 1 (Nat.log 2 n / 2)
private def decay : ℝ := 99999/100000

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

private theorem window_integ {D : Set ℝ} (hD : MeasurableSet D) :
    IntervalIntegrable (D.indicator (fun _ => (1:ℝ))) MeasureTheory.volume (0:ℝ) 1 :=
  ⟨intervalIntegrable_const.1.indicator hD, intervalIntegrable_const.2.indicator hD⟩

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

private def arcs (n Q : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧
    |t - (a:ℝ)/q| ≤ (Q:ℝ)/((q:ℝ)*n)}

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

private def primeLog (k : ℕ) : ℝ := if k.Prime then Real.log (k:ℝ) else 0
private def bulk (n k : ℕ) : ℝ := primeLog k - if k^3≤n then primeLog k else 0
private def energy (n : ℕ) (t : ℝ) : ℝ :=
  ‖∑ k ∈ Finset.range (n+1), (bulk n k:ℂ) *
    Complex.exp (((2*Real.pi*((k:ℝ)*t):ℝ):ℂ)*Complex.I)‖^2
private def grid (n : ℕ) := (Nat.log 2 (n+2))^2
private def height (n j : ℕ) : ℝ := (2:ℝ)^j*((n:ℝ)*(1+Real.log (n:ℝ))^4)
private def bin (n j : ℕ) : Set ℝ := {t : ℝ |
  t ∉ arcs n (grid n) ∧ (1:ℝ)/2 < packet (length n) t/(length n:ℝ) ∧
  t ∉ arcs n ((grid n)^2) ∧ height n j < energy n t ∧ energy n t ≤ 2*height n j}

/-- The initial-strip estimate for the exact high-prime sum of L-goldbach-cut-073c33896df9cbcd8c0d2ec1. -/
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

theorem PacketMediumLowerPressure.improved_frozen_initial_strip :
    ∃ (x1 : ℕ),   ∀ x2 ≥ x1,     have x4 : ℕ := Max.max (1 : ℕ) (Nat.log (2 : ℕ) x2 / (2 : ℕ));     have x5 : ℕ := Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ);     have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x6 ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - ↑x9 / ↑x8| ≤ ↑x6 / (↑x8 * ↑x2)};     have x7 : ℕ → ℝ := fun (x7 : ℕ) => if Nat.Prime x7 then Real.log ↑x7 else (0 : ℝ);     have x8 : ℝ → ℝ := fun (x8 : ℝ) => ‖∑ x9 ∈ Finset.range (x2 + (1 : ℕ)), ↑(x7 x9 - if x9 ^ (3 : ℕ) ≤ x2 then x7 x9 else (0 : ℝ)) * Complex.exp (↑((2 : ℝ) * Real.pi * (↑x9 * x8)) * Complex.I)‖ ^ (2 : ℕ);     have x9 : ℝ := (1 : ℝ) + Real.log ↑x2;     ∀ (x10 : ℕ),       (1000 : ℕ) * x10 ≤ (260 : ℕ) * x4 →         have x12 : ℝ := (2 : ℝ) ^ x10 * (↑x2 * x9 ^ (4 : ℕ));         x12 * ∫ (x13 : ℝ) in (0 : ℝ)..(1 : ℝ), {x14 : ℝ | x14 ∉ x6 x5 ∧ (1 / 2 : ℝ) < (∑ x15 ∈ Finset.range x4, Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x15 + (1 : ℕ)) * x14)) / ↑x4 ∧ x14 ∉ x6 (x5 ^ (2 : ℕ)) ∧ x12 < x8 x14 ∧ x8 x14 ≤ (2 : ℝ) * x12}.indicator (fun (x14 : ℝ) => (1 : ℝ)) x13 ≤ ↑x2 / ((100000 : ℝ) * x9 ^ (2 : ℕ)) :=
  PacketMediumLowerPressure.actual_prime_strip


/- Append the body after PacketMediumLowerPressure so its private moments
and the period-doubling identities are in scope. -/

namespace PacketMediumLowerPressure

noncomputable section

open MeasureTheory Real Finset

private theorem continuous_series_grid (m : ℕ) : Continuous (series m) := by
  unfold series
  fun_prop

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

theorem resonantGrid_early_tail (m : ℕ) :
    volume.real (PacketExteriorGrid.packetTailRegion m ((m : ℝ)/32)) ≤
      Real.exp (-(m : ℝ)/2048) := by
  have h := PacketExteriorGrid.volumeReal_packetTailRegion_le_of_moment
    m ((m : ℝ)/32) (by norm_num : (0 : ℝ) ≤ 1/32) (gaussian_grid_moment (1/32) m)
  refine h.trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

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

private def earlyFactor : ℝ := Real.exp (1/2048 : ℝ)

private def lateFactor (T : ℝ) : ℝ := T * Real.exp ((13/50 : ℝ) * Real.log 2)

private def logarithmFactor : ℝ := 1 + (Real.log 2)⁻¹

private theorem saving_le_earlyGridExponent : saving ≤ earlyGridExponent := by
  have hlog0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog1 : Real.log 2 ≤ 1 := by
    simpa only [show (2:ℝ)-1 = 1 by norm_num] using
      Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  unfold saving earlyGridExponent
  rw [le_div_iff₀ (mul_pos (by norm_num) hlog0)]
  linarith only [hlog1]

private theorem packetLength_cutoff_square_le {n : ℕ} (hn : 4 ≤ n) :
    ((2^packetLength n : ℕ) : ℝ)^2 ≤ (n : ℝ) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hp : 0 < ((2^packetLength n : ℕ) : ℝ)^2 := by positivity
  refine (Real.log_le_log_iff hp hn0).mp ?_
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.log_pow, Nat.cast_ofNat]
  nlinarith only [twice_packetLength_mul_logTwo_le_log hn]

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

private theorem log_natCast_le {D n : ℕ} (hn : 1 ≤ n) (hD : D ≤ n) :
    Real.log (D : ℝ) ≤ Real.log (n : ℝ) := by
  by_cases h : D = 0
  · simpa [h] using Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)) (Nat.cast_le.mpr hD)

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

private theorem selected_mem_range {q a : ℕ} {R : Set ℝ}
    (ha : a ∈ PacketMaskedBlock.selectedCenters q R) : a ≤ q := by
  classical
  exact Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp ha).1)

private theorem count_nonneg (R : Set ℝ) (q : ℕ) : 0 ≤ PacketPressureGlue.count R q := by
  unfold PacketPressureGlue.count
  positivity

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

private theorem count_le_mul_add_two {R : Set ℝ} {q : ℕ} (hq : 0 < q) (K : ℝ)
    (h : PacketPressureGlue.count R q/(q : ℝ) ≤ K + 2/(q : ℝ)) :
    PacketPressureGlue.count R q ≤ K*(q : ℝ) + 2 := by
  have hq0 : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hh := (div_le_iff₀ hq0).mp h
  rwa [add_mul, div_mul_cancel₀ _ hq0.ne'] at hh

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

/-- The right-hand side of `PacketPressureGlue.energy_le_center_profile` satisfies a fixed
power saving for any set where the full dyadic packet exceeds half its length. -/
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

/-- The finite energy of bounded, weighted progressions on the resonant exterior
has a uniform power saving at all sufficiently large packet lengths. -/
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

/-- Adapted from goldbach-proofs PR #2468, revision
3d9be84b446f4e30f46b52e1c83dc7e49e4535d9 (Apache-2.0). -/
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



def cap (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (2/7 : ℝ)⌋₊

def cutoff (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1/16 : ℝ)⌋₊

def arcs (n : ℕ) : Set ℝ := {t : ℝ | ∃ q a : ℕ,
  1 ≤ q ∧ q ≤ cap n ∧ a ≤ q ∧ a.Coprime q ∧
    |t - (a : ℝ) / q| ≤ (cap n : ℝ) / ((q : ℝ) * n)}

def typeII (n m : ℕ) : ℝ :=
  ∑ a ∈ m.divisors.filter (fun a => cutoff n < a ∧ cutoff n < m / a),
    (∑ d ∈ a.divisors.filter (fun d => cutoff n < d), (μ d : ℝ)) * Λ (m / a)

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

/-- Exterior energy of the terms of Vaughan's identity omitted by its Type-II sum. -/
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

/-- The omitted terms have an arbitrarily small logarithmically scaled energy on
the exterior of the exact denominator cap in the medium-bin task. -/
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

def primesAtStep (n U s : ℕ) : Finset ℕ :=
  s.divisors.filter fun p => p.Prime ∧ U < p ∧ p ≤ n.sqrt ∧ s/p ≤ U

def firstIndex (U s p : ℕ) : ℕ := U/(s/p)+1

def length (n U s p : ℕ) : ℕ := n/s-U/(s/p)

noncomputable def coefficient (s p : ℕ) : ℂ :=
  -(μ (s/p) : ℂ) * (Real.log (p:ℝ) : ℂ)

theorem length_le (n U s p : ℕ) : length n U s p ≤ n/s := Nat.sub_le _ _

/-- At a fixed progression step s, the possible prime factors p divide s.
Their log weights, even after taking absolute values, sum to at most log s. -/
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


def smallPrimes (n U : ℕ) : Finset ℕ :=
  (Ioc U n.sqrt).filter Nat.Prime

/-- Group a double sum over a short divisor and a prime by their product.
A divisor of the new step recovers the original short divisor exactly. -/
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

/-- The divisor sum over a positive product, written as the corresponding
finite hyperbola. The weight may depend on the product and first factor. -/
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

noncomputable def tail (U a : ℕ) : ℂ :=
  ∑ d ∈ a.divisors.filter (fun d => U < d), (μ d : ℂ)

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

noncomputable def phase (m : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (((2*Real.pi*(m:ℝ)*t:ℝ):ℂ)*Complex.I)

noncomputable def shortPrimeSum (n U : ℕ) (t : ℝ) : ℂ :=
  ∑ p ∈ PacketShortPrimeProgressions.smallPrimes n U,
    (Real.log (p:ℝ):ℂ) *
    ∑ a ∈ Ioc U (n/p), tail U a * phase (a*p) t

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

/-- The part with prime factor at most sqrt n is exactly a finite
mixture of geometric progressions of step at most U*sqrt n. -/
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


noncomputable def shortCoefficient (n U m : ℕ) : ℂ :=
  ∑ a ∈ m.divisors.filter (fun a => U < a ∧ m/a ∈ PacketShortPrimeProgressions.smallPrimes n U),
    tail U a * (Real.log ((m/a:ℕ):ℝ):ℂ)

/-- The small-prime hyperbola agrees with the divisor coefficients in
the ordinary-length exponential sum. -/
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

noncomputable def weightedCoefficient (U m : ℕ) (v : ℕ → ℝ) : ℂ :=
  ∑ a ∈ m.divisors.filter (fun a => U < a ∧ U < m/a),
    PacketShortPrimeSpectrum.tail U a * (v (m/a):ℂ)

noncomputable def shortWeight (n U k : ℕ) : ℝ :=
  if k ∈ PacketShortPrimeProgressions.smallPrimes n U then Real.log (k:ℝ) else 0

noncomputable def longWeight (n k : ℕ) : ℝ :=
  if k.Prime ∧ n.sqrt < k then Real.log (k:ℝ) else 0

noncomputable def powerWeight (k : ℕ) : ℝ :=
  if k.Prime then 0 else vonMangoldt k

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

/-- Exact Type II coefficient split by the prime-power status and size
of its von Mangoldt factor. -/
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

/-- The prime above the square-root boundary is unique. -/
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

/-- A proper power above U has a square divisor whose root exceeds R
whenever R cubed is at most U. -/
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

def squareMultiples (n r : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun m => r^2 ∣ m

def squareSupport (n R : ℕ) : Finset ℕ :=
  (Ioc R n).biUnion (squareMultiples n)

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

/-- A square divisor with large root places its multiples in a
set of size O(n log n / R). -/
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

private theorem powerWeight_nonneg (k : ℕ) : 0 ≤ PacketTypeIISplit.powerWeight k := by
  unfold PacketTypeIISplit.powerWeight
  split_ifs <;> simp [vonMangoldt_nonneg]

private theorem powerWeight_le (k : ℕ) : PacketTypeIISplit.powerWeight k ≤ vonMangoldt k := by
  unfold PacketTypeIISplit.powerWeight
  split_ifs <;> simp [vonMangoldt_nonneg]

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

/-- A uniform divisor-count bound B gives a global square budget
for the coefficient error from the higher prime powers. -/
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

noncomputable def weightedReal (U m : ℕ) (v : ℕ → ℝ) : ℝ :=
  ∑ a ∈ m.divisors.filter (fun a => U < a ∧ U < m / a),
    (∑ d ∈ a.divisors.filter (fun d => U < d), (μ d : ℝ)) * v (m/a)

theorem cast_weightedReal (U m : ℕ) (v : ℕ → ℝ) :
    (weightedReal U m v : ℂ) = PacketTypeIISplit.weightedCoefficient U m v := by
  unfold weightedReal PacketTypeIISplit.weightedCoefficient PacketShortPrimeSpectrum.tail
  push_cast
  rfl

noncomputable def longPrimeSum (n : ℕ) (t : ℝ) : ℂ :=
  exponentialSum n (fun m => weightedReal (PacketMediumTypeIExterior.cutoff n) m
    (PacketTypeIISplit.longWeight n)) t

noncomputable def powerSum (n : ℕ) (t : ℝ) : ℂ :=
  exponentialSum n (fun m => weightedReal (PacketMediumTypeIExterior.cutoff n) m
    PacketTypeIISplit.powerWeight) t

private theorem range_eq_insert_Icc (n : ℕ) :
    range (n+1) = insert 0 (Finset.Icc 1 n) := by
  ext m
  simp only [mem_range,mem_insert,Finset.mem_Icc]
  omega

/-- Exact Type II split at U = floor(n^(1/16)). The long sum uses only
prime factors p > sqrt n, while the other two terms contain the small
prime factors and the proper prime powers. -/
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

private theorem masked_eq_setIntegral {R : Set ℝ} (hR : MeasurableSet R) (f : ℝ → ℝ) :
    (∫ t in (0:ℝ)..1, R.indicator f t) = ∫ t in R ∩ Set.Ioc (0:ℝ) 1, f t := by
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator hR, Set.inter_comm]

private theorem square_integral_mono {R S : Set ℝ} (hRS : R ⊆ S)
    {F : ℝ → ℂ} (hF : Continuous F) :
    (∫ t in R ∩ Set.Ioc (0:ℝ) 1, ‖F t‖^2) ≤
      ∫ t in S ∩ Set.Ioc (0:ℝ) 1, ‖F t‖^2 := by
  exact setIntegral_mono_set ((hF.norm.pow 2).intervalIntegrable (0:ℝ) 1 |>.1.mono_set
    Set.inter_subset_right) (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall fun _ hx => ⟨hRS hx.1, hx.2⟩)

/-- The short progression component, prime powers and the Type I terms have
arbitrarily small square error on the resonant exterior. -/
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

def arcsAt (n b : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ b ∧ a ≤ q ∧ a.Coprime q ∧
    |t - (a:ℝ)/q| ≤ (b:ℝ)/((q:ℝ)*n)}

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


def gridCutoff (n : ℕ) : ℕ := Nat.log 2 (n+2)^2

def resonanceMask (n : ℕ) : Set ℝ :=
  {t : ℝ | t ∉ arcsAt n (gridCutoff n) ∧
    (1/2:ℝ) < dyadicCosineSum (packetLength n) t / (packetLength n : ℝ) ∧
    t ∉ arcsAt n ((gridCutoff n)^2)}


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

import Goldbach.PowerSavingDefs

/-! Positive dyadic factor tuples and the exact Heath–Brown box partition. -/

namespace Goldbach

open Finset
open scoped Classical

noncomputable section

namespace TypeI

def coordinateSet {X : ℕ} (box : Box X) (i : Fin (box.j + box.j)) : Finset ℕ :=
  (J_N (box.D i)).filter fun n => i.val < box.j → n ≤ z X

def coordinateWeight {X : ℕ} (box : Box X) (i : Fin (box.j + box.j)) (n : ℕ) : ℂ :=
  if i.val < box.j then (ArithmeticFunction.moebius n : ℂ)
  else if i.val = box.j then (Real.log n : ℂ)
  else 1

def boxSign {X : ℕ} (box : Box X) : ℂ :=
  (-1 : ℂ) ^ box.level.val * (kHB.choose box.j : ℂ)

theorem box_D_pos {X : ℕ} (box : Box X) (i : Fin (box.j + box.j)) : 0 < box.D i :=
  pow_pos (by decide) _

theorem coordinateSet_lower {X : ℕ} (box : Box X) (i : Fin (box.j + box.j)) {n : ℕ}
    (hn : n ∈ coordinateSet box i) : box.D i ≤ n :=
  (mem_Ico.mp (mem_filter.mp hn).1).1

theorem card_coordinateSet_le {X : ℕ} (box : Box X) (i : Fin (box.j + box.j)) :
    (coordinateSet box i).card ≤ box.D i := by
  unfold coordinateSet
  refine (card_filter_le _ _).trans_eq ?_
  unfold J_N
  rw [Nat.card_Ico]
  omega

theorem norm_boxSign_le {X : ℕ} (box : Box X) : ‖boxSign box‖ ≤ 16 := by
  rw [boxSign, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast]
  exact_mod_cast (Nat.choose_le_two_pow kHB box.j : kHB.choose box.j ≤ 16)

private theorem weight_append {X : ℕ} (box : Box X)
    (t : (Fin box.j → ℕ) × (Fin box.j → ℕ)) :
    (box.weight t : ℂ) = ∏ i, coordinateWeight box i (Fin.append t.1 t.2 i) := by
  rw [Box.weight, Complex.ofReal_mul, Complex.ofReal_prod]
  conv_rhs => rw [Fin.prod_univ_add (a := box.j) (b := box.j)]
  simp only [Fin.append_left, Fin.append_right]
  congr 1
  · apply prod_congr rfl
    intro i _
    simp [coordinateWeight, i.isLt]
  · rw [Fin.prod_univ_succ]
    have hfirst : coordinateWeight box (Fin.natAdd box.j (0 : Fin box.j)) (t.2 0) =
        (Real.log (t.2 0) : ℂ) := by
      have hv : (Fin.natAdd box.j (0 : Fin box.j)).val = box.j := by simp
      rw [coordinateWeight, hv, if_neg (lt_irrefl _), if_pos rfl]
    have hrest : (∏ i : Fin box.level.val,
        coordinateWeight box (Fin.natAdd box.j i.succ) (t.2 i.succ)) = 1 := by
      refine prod_eq_one fun i _ => ?_
      have hv : (Fin.natAdd box.j i.succ).val = box.j + (i.val + 1) := rfl
      rw [coordinateWeight, hv, if_neg (by omega), if_neg (by omega)]
    rw [hfirst, hrest, mul_one]

private theorem mem_box_tuples_iff {X n : ℕ} (box : Box X) (hn : n ≠ 0)
    (t : (Fin box.j → ℕ) × (Fin box.j → ℕ)) :
    t ∈ box.tuples n ↔
      Fin.append t.1 t.2 ∈ Fintype.piFinset (coordinateSet box) ∧
      (∏ i, Fin.append t.1 t.2 i) = n := by
  simp only [Box.tuples, mem_filter, mem_heathBrownFactorizations,
    Fintype.mem_piFinset, coordinateSet, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  constructor
  · rintro ⟨⟨hprod, _, hcut⟩, hdyadic⟩
    refine ⟨fun i => ⟨hdyadic i, fun hi => ?_⟩, hprod⟩
    let j : Fin box.j := ⟨i.val, hi⟩
    have hji : Fin.castAdd box.j j = i := Fin.ext rfl
    simpa only [← hji, Fin.append_left] using hcut j
  · rintro ⟨hall, hprod⟩
    refine ⟨⟨hprod, hn, fun i => ?_⟩, fun i => (hall i).1⟩
    simpa only [Fin.append_left] using (hall (Fin.castAdd box.j i)).2 i.isLt

theorem box_val_eq_factors {X : ℕ} (box : Box X) (α : ℝ) :
    box.val α = boxSign box *
      ∑ t ∈ (Fintype.piFinset (coordinateSet box)).filter (fun t => (∏ i, t i) ≤ Y X),
        (∏ i, coordinateWeight box i (t i)) * e (((∏ i, t i : ℕ) : ℝ) * α) := by
  let all := (Fintype.piFinset (coordinateSet box)).filter (fun t => (∏ i, t i) ≤ Y X)
  have hmaps : ∀ t ∈ all, (∏ i, t i) ∈ Icc 1 (Y X) := by
    intro t ht
    obtain ⟨hcoord, hprod⟩ := mem_filter.mp ht
    refine mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr ?_, hprod⟩
    exact ne_of_gt (prod_pos fun i _ =>
      (box_D_pos box i).trans_le (coordinateSet_lower box i (Fintype.mem_piFinset.mp hcoord i)))
  unfold Box.val
  change boxSign box * _ = boxSign box * _
  congr 1
  rw [← sum_fiberwise_of_maps_to hmaps]
  apply sum_congr rfl
  intro n hn
  rw [Complex.ofReal_sum, sum_mul]
  refine sum_equiv (Fin.appendEquiv box.j box.j) ?_ ?_
  · intro t
    have hn' : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
    change t ∈ box.tuples n ↔ Fin.append t.1 t.2 ∈ all.filter _
    rw [mem_box_tuples_iff box hn']
    simp only [all, mem_filter, and_assoc, and_congr_right_iff]
    intro _
    constructor
    · intro ht
      exact ⟨ht ▸ (mem_Icc.mp hn).2, ht⟩
    · exact And.right
  · intro t ht
    have hn' : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
    have hprod := ((mem_box_tuples_iff box hn' t).mp ht).2
    change (box.weight t : ℂ) * _ =
      (∏ i, coordinateWeight box i (Fin.append t.1 t.2 i)) *
        e (((∏ i, Fin.append t.1 t.2 i : ℕ) : ℝ) * α)
    rw [weight_append box t, hprod]

private def boxEquiv (X : ℕ) :
    Box X ≃ Σ l : Fin kHB, Fin ((l.val + 1) + (l.val + 1)) → Fin (dyadicLevels (Y X)) where
  toFun box := ⟨box.level, box.exponent⟩
  invFun d := ⟨d.1, d.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem box_card_bound (X : ℕ) (hY : 0 < Y X) :
    (boxes X).card ≤ 4 * (1 + Nat.log 2 (Y X)) ^ 8 := by
  have hlevels : dyadicLevels (Y X) = 1 + Nat.log 2 (Y X) := by
    simp [dyadicLevels, hY.ne', Nat.add_comm]
  calc
    _ ≤ Fintype.card (Box X) := card_le_univ _
    _ = ∑ i : Fin kHB, (1 + Nat.log 2 (Y X)) ^ ((i.val + 1) + (i.val + 1)) := by
      rw [Fintype.card_congr (boxEquiv X), Fintype.card_sigma]
      simp [hlevels]
    _ ≤ ∑ _i : Fin kHB, (1 + Nat.log 2 (Y X)) ^ 8 := by
      apply sum_le_sum
      intro i _
      have hi := i.isLt
      change i.val < 4 at hi
      exact Nat.pow_le_pow_right (by omega) (by omega)
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, kHB]
      rfl

private theorem hb_level_partition {X n : ℕ} (hn : n ∈ Icc 1 (Y X)) (l : Fin kHB) :
    let j := l.val + 1
    (∑ t ∈ heathBrownFactorizations (z X) j n,
      (∏ i, (ArithmeticFunction.moebius (t.1 i) : ℝ)) * Real.log (t.2 0)) =
      ∑ ep : Fin (j + j) → Fin (dyadicLevels (Y X)),
        if (Box.mk l ep).U ≤ Y X then
          ∑ t ∈ (Box.mk l ep).tuples n, (Box.mk l ep).weight t
        else 0 := by
  intro j
  let tuples := heathBrownFactorizations (z X) j n
  let weight : (Fin j → ℕ) × (Fin j → ℕ) → ℝ :=
    fun t => (∏ i, (ArithmeticFunction.moebius (t.1 i) : ℝ)) * Real.log (t.2 0)
  let good := fun (ep : Fin (j + j) → Fin (dyadicLevels (Y X)))
      (t : (Fin j → ℕ) × (Fin j → ℕ)) =>
    ∀ i, Fin.append t.1 t.2 i ∈ J_N ((Box.mk l ep).D i)
  have hY : 0 < Y X := (mem_Icc.mp hn).1.trans (mem_Icc.mp hn).2
  change ∑ t ∈ tuples, weight t =
    ∑ ep, if (Box.mk l ep).U ≤ Y X then ∑ t ∈ tuples.filter (good ep), weight t else 0
  calc
    _ = ∑ t ∈ tuples, ∑ ep, if (Box.mk l ep).U ≤ Y X ∧ good ep t then weight t else 0 := by
      apply sum_congr rfl
      intro t ht
      obtain ⟨hprod, hn0, _⟩ := mem_heathBrownFactorizations.mp ht
      let coords := Fin.append t.1 t.2
      have hprod' : (∏ i, coords i) = n := by
        simpa only [coords, Fin.prod_univ_add, Fin.append_left, Fin.append_right] using hprod
      have hcoords (i : Fin (j + j)) : coords i ∈ Icc 1 (Y X) := by
        have hdvd : coords i ∣ n := hprod' ▸ dvd_prod_of_mem coords (mem_univ i)
        have hi := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn0)
        exact mem_Icc.mpr ⟨hi, (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd).trans (mem_Icc.mp hn).2⟩
      let ep : Fin (j + j) → Fin (dyadicLevels (Y X)) := fun i =>
        ⟨Nat.log 2 (coords i), by
          rw [dyadicLevels, if_neg hY.ne']
          exact Nat.lt_succ_of_le (Nat.log_mono_right (mem_Icc.mp (hcoords i)).2)⟩
      have hgood : good ep t := by
        intro i
        have hi := (mem_Icc.mp (hcoords i)).1
        change coords i ∈ Ico (2 ^ Nat.log 2 (coords i)) (2 * 2 ^ Nat.log 2 (coords i))
        refine mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (by omega), ?_⟩
        rw [mul_comm, ← pow_succ]
        exact Nat.lt_pow_succ_log_self (by decide) _
      have hU : (Box.mk l ep).U ≤ Y X := by
        exact (show (Box.mk l ep).U ≤ ∏ i, coords i from
          prod_le_prod' fun i _ => (mem_Ico.mp (hgood i)).1).trans (hprod'.symm ▸ (mem_Icc.mp hn).2)
      rw [sum_eq_single ep]
      · rw [if_pos ⟨hU, hgood⟩]
      · intro ep' _ hne
        refine if_neg fun ⟨_, hgood'⟩ => hne ?_
        funext i
        apply Fin.ext
        have hi := mem_Ico.mp (hgood' i)
        change 2 ^ (ep' i).val ≤ coords i ∧ coords i < 2 * 2 ^ (ep' i).val at hi
        rw [mul_comm 2, ← pow_succ] at hi
        exact (Nat.log_eq_of_pow_le_of_lt_pow hi.1 hi.2).symm
      · simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro ep _
      by_cases h : (Box.mk l ep).U ≤ Y X
      · simp only [h, true_and, if_true, sum_filter]
      · simp [h]

private theorem hb_point_boxes (X n : ℕ) (hn : n ∈ Icc 1 (Y X)) :
    vM n = ∑ box ∈ boxes X, boxSign box * ((∑ t ∈ box.tuples n, box.weight t : ℝ) : ℂ) := by
  have hY : n ≤ Y X := (mem_Icc.mp hn).2
  have hpow : Y X < (z X + 1) ^ kHB := by
    have hbase : 0 ≤ 2 * x X := by unfold x; positivity
    have hfloor : (2 * x X) ^ (1 / 4 : ℝ) < (z X : ℝ) + 1 := Nat.lt_floor_add_one _
    have hp := pow_lt_pow_left₀ hfloor (Real.rpow_nonneg hbase _) (by decide : 4 ≠ 0)
    rw [← Real.rpow_mul_natCast hbase] at hp
    norm_num at hp
    change 2 * (X : ℝ) < ((z X : ℝ) + 1) ^ 4 at hp
    exact_mod_cast hp
  rw [vM, heathBrown_identity_pointwise kHB (z X) n (by decide) (mem_Icc.mp hn).1 (hY.trans_lt hpow),
    ← Fin.sum_univ_eq_sum_range]
  rw [boxes, sum_filter]
  rw [← (boxEquiv X).symm.sum_comp (fun box =>
    if box.U ≤ Y X then boxSign box * ((∑ t ∈ box.tuples n, box.weight t : ℝ) : ℂ) else 0)]
  rw [Fintype.sum_sigma]
  rw [Complex.ofReal_sum]
  apply sum_congr rfl
  intro l _
  rw [Complex.ofReal_mul, hb_level_partition hn l, Complex.ofReal_sum, mul_sum]
  apply sum_congr rfl
  intro ep _
  by_cases h : (Box.mk l ep).U ≤ Y X <;>
    simp [boxEquiv, boxSign, h, Complex.ofReal_mul, Complex.ofReal_pow]

theorem hb_boxes : ps_hb_boxes := by
  intro X hX
  refine ⟨fun α => ?_, box_card_bound X (by unfold Y; omega)⟩
  unfold S expSum
  calc
    _ = ∑ n ∈ Icc 1 (Y X), ∑ box ∈ boxes X,
        boxSign box * (((∑ t ∈ box.tuples n, box.weight t : ℝ) : ℂ) * e ((n : ℝ) * α)) := by
      apply sum_congr rfl
      intro n hn
      rw [hb_point_boxes X n hn, sum_mul]
      simp only [mul_assoc]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro box _
      rw [← mul_sum]
      rfl

end TypeI

end
end Goldbach

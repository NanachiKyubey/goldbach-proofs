import Goldbach.PowerSavingTypeIAuxBoxes
import Goldbach.PowerSavingTypeIAuxBlocks

/-! Pointwise estimates for short boxes and for boxes with a distinguished smooth coordinate. -/

namespace Goldbach.TypeI

open Finset
open scoped Classical

noncomputable section

theorem one_le_L (X : ℕ) : 1 ≤ L X := by
  have hy : (2 * x X) = (Y X : ℝ) := by simp [Y, x]
  rw [L, hy]
  linarith only [Real.log_natCast_nonneg (Y X)]

private theorem log_le_L {X n : ℕ} (hn : 1 ≤ n) (hnY : n ≤ Y X) : Real.log n ≤ L X := by
  have hy : (2 * x X) = (Y X : ℝ) := by simp [Y, x]
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hn : 0 < (n : ℝ))
    (Nat.cast_le.mpr hnY : (n : ℝ) ≤ Y X)
  rw [L, hy]
  linarith only [hlog]

private theorem coordinateWeight_norm_le {X : ℕ} (box : Box X) (i : Fin (box.j + box.j))
    {n : ℕ} (hn : 1 ≤ n) (hnY : n ≤ Y X) : ‖coordinateWeight box i n‖ ≤ L X := by
  unfold coordinateWeight
  split
  · rw [Complex.norm_intCast]
    have hmu : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
    exact hmu.trans (one_le_L X)
  · split
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg _)]
      exact log_le_L hn hnY
    · simpa using one_le_L X

private theorem weight_prod_le {X n : ℕ} (box : Box X) (select : Fin n → Fin (box.j + box.j))
    (t : Fin n → ℕ) (ht : ∀ i, 1 ≤ t i) (hprod : (∏ i, t i) ≤ Y X) :
    ‖∏ i, coordinateWeight box (select i) (t i)‖ ≤ L X ^ n := by
  have hpos : 0 < ∏ i, t i := prod_pos (fun i _ => ht i)
  rw [norm_prod]
  calc
    _ ≤ ∏ _i : Fin n, L X := by
      apply prod_le_prod (fun _ _ => norm_nonneg _)
      intro i _
      exact coordinateWeight_norm_le box (select i) (ht i)
        ((Nat.le_of_dvd hpos (dvd_prod_of_mem t (mem_univ i))).trans hprod)
    _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]

theorem short_box_bound {X : ℕ} (box : Box X) (α : ℝ) :
    ‖box.val α‖ ≤ 16 * L X ^ 8 * (box.U : ℝ) := by
  let tuples := (Fintype.piFinset (coordinateSet box)).filter (fun t => (∏ i, t i) ≤ Y X)
  have hcard : tuples.card ≤ box.U := by
    refine (card_filter_le _ _).trans ?_
    rw [Fintype.card_piFinset, Box.U]
    exact prod_le_prod' (fun i _ => card_coordinateSet_le box i)
  have hsize : box.j + box.j ≤ 8 := by
    have hi := box.level.isLt
    change box.level.val < 4 at hi
    change (box.level.val + 1) + (box.level.val + 1) ≤ 8
    omega
  rw [box_val_eq_factors, norm_mul]
  apply (mul_le_mul_of_nonneg_right (norm_boxSign_le box) (norm_nonneg _)).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ ∑ t ∈ tuples, ‖(∏ i, coordinateWeight box i (t i)) * e (((∏ i, t i : ℕ) : ℝ) * α)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _t ∈ tuples, L X ^ 8 := by
      apply sum_le_sum
      intro t ht
      obtain ⟨hcoords, hprod⟩ := mem_filter.mp ht
      rw [norm_mul, Exc.norm_e, mul_one]
      exact (weight_prod_le box id t (fun i =>
        (box_D_pos box i).trans_le (coordinateSet_lower box i (Fintype.mem_piFinset.mp hcoords i)))
        hprod).trans (pow_le_pow_right₀ (one_le_L X) hsize)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard)
        (pow_nonneg (zero_le_one.trans (one_le_L X)) _)

/-- Reindex a translated interval by natural numbers starting at zero. -/
private theorem phase_range_norm_le (hgeom : ps_interval_geom) (lo length cap : ℕ) (y : ℝ)
    (hlen : length ≤ cap) :
    ‖∑ j ∈ range length, e (((lo + j : ℕ) : ℝ) * y)‖ ≤ geomMajorant cap y := by
  have he : intervalGeom lo length y =
      ∑ j ∈ range length, e (((lo + j : ℕ) : ℝ) * y) := by
    rw [intervalGeom, Int.Ico_eq_finset_map, sum_map, add_sub_cancel_left, Int.toNat_natCast]
    apply sum_congr rfl
    intro j _
    congr 2
  rw [← he]
  obtain ⟨htriv, hrecip⟩ := hgeom lo length y
  have hcap := htriv.trans (Nat.cast_le.mpr hlen)
  rw [geomMajorant]
  split
  · exact hcap
  · rename_i hne
    exact le_min hcap (hrecip (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)))

/-- The variation in summation by parts is bounded by the last logarithm. -/
private theorem log_phase_range_norm_le (hgeom : ps_interval_geom) {X lo length cap : ℕ} (y : ℝ)
    (hlo : 1 ≤ lo) (hlen : length ≤ cap) (hhi : lo + length ≤ Y X + 1) :
    ‖∑ j ∈ range length, (Real.log (lo + j : ℕ) : ℂ) * e (((lo + j : ℕ) : ℝ) * y)‖ ≤
      2 * L X * geomMajorant cap y := by
  by_cases hz : length = 0
  · rw [hz, range_zero, sum_empty, norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans (one_le_L X)))
      (geomMajorant_nonneg _ _)
  let w (j : ℕ) := Real.log (lo + j : ℕ)
  let g (j : ℕ) := e (((lo + j : ℕ) : ℝ) * y)
  let G (j : ℕ) := ∑ i ∈ range j, g i
  let U := geomMajorant cap y
  have hU : 0 ≤ U := geomMajorant_nonneg _ _
  have hL : 0 ≤ L X := zero_le_one.trans (one_le_L X)
  have hG {j : ℕ} (hj : j ≤ length) : ‖G j‖ ≤ U :=
    phase_range_norm_le hgeom lo j cap y (hj.trans hlen)
  have hw (j : ℕ) : 0 ≤ w j := Real.log_natCast_nonneg _
  have hmon (j : ℕ) : w j ≤ w (j + 1) := by
    apply Real.log_le_log (Nat.cast_pos.mpr (show 0 < lo + j by omega))
    exact Nat.cast_le.mpr (by omega)
  have hlast : w (length - 1) ≤ L X := log_le_L (by omega) (by omega)
  change ‖∑ j ∈ range length, w j • g j‖ ≤ 2 * L X * U
  rw [sum_range_by_parts]
  change ‖w (length - 1) • G length -
    ∑ j ∈ range (length - 1), (w (j + 1) - w j) • G (j + 1)‖ ≤ 2 * L X * U
  calc
    _ ≤ ‖w (length - 1) • G length‖ +
        ∑ j ∈ range (length - 1), ‖(w (j + 1) - w j) • G (j + 1)‖ := by
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ L X * U + ∑ j ∈ range (length - 1), (w (j + 1) - w j) * U := by
      apply add_le_add
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw _)]
        exact mul_le_mul hlast (hG le_rfl) (norm_nonneg _) hL
      · apply sum_le_sum
        intro j hj
        have hdiff := sub_nonneg.mpr (hmon j)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hdiff]
        apply mul_le_mul_of_nonneg_left (hG _) hdiff
        have hj' := mem_range.mp hj
        omega
    _ = L X * U + (w (length - 1) - w 0) * U := by
      rw [← sum_mul, sum_range_sub]
    _ ≤ _ := by
      have hvar : w (length - 1) - w 0 ≤ L X := by linarith only [hlast, hw 0]
      have h := mul_le_mul_of_nonneg_right hvar hU
      linarith only [h]

private theorem smooth_interval_norm_le (hgeom : ps_interval_geom) {X : ℕ} (box : Box X)
    (i : Fin (box.j + box.j)) (hi : box.j ≤ i.val) (last : ℕ)
    (hlo : box.D i ≤ last) (hhi : last ≤ 2 * box.D i) (hY : last ≤ Y X + 1) (y : ℝ) :
    ‖∑ n ∈ Ico (box.D i) last, coordinateWeight box i n * e ((n : ℝ) * y)‖ ≤
      2 * L X * geomMajorant (box.D i) y := by
  let D := box.D i
  let length := last - D
  have he : D + length = last := Nat.add_sub_of_le hlo
  have hlen : length ≤ D := by dsimp [length, D]; omega
  have hshift : (∑ n ∈ Ico D last, coordinateWeight box i n * e ((n : ℝ) * y)) =
      ∑ j ∈ range length, coordinateWeight box i (D + j) * e (((D + j : ℕ) : ℝ) * y) := by
    rw [← Nat.Ico_zero_eq_range]
    have h := sum_Ico_add (fun n : ℕ => coordinateWeight box i n * e ((n : ℝ) * y)) 0 length D
    simpa only [zero_add, Nat.add_comm length D, he] using h.symm
  rw [hshift]
  simp only [coordinateWeight, Nat.not_lt.mpr hi, if_false]
  by_cases hlog : i.val = box.j
  · simp only [hlog, if_true]
    exact log_phase_range_norm_le hgeom y (box_D_pos box i) hlen (he ▸ hY)
  · simp only [hlog, if_false, one_mul]
    have hU := geomMajorant_nonneg D y
    have hL := one_le_L X
    apply (phase_range_norm_le hgeom D length D y hlen).trans
    nlinarith only [hU, mul_nonneg (sub_nonneg.mpr hL) hU]

private def otherFactors {X : ℕ} (box : Box X) (i : Fin (box.j + box.j)) :
    Finset (Fin (box.j + box.level.val) → ℕ) :=
  (Fintype.piFinset fun j => coordinateSet box (i.succAbove j)).filter
    fun t => (∏ j, t j) ≤ Y X / box.D i

private def smoothFactors {X : ℕ} (box : Box X) (i : Fin (box.j + box.j)) (k : ℕ) : Finset ℕ :=
  (coordinateSet box i).filter fun n => n * k ≤ Y X

private theorem otherFactors_pos {X : ℕ} (box : Box X) (i : Fin (box.j + box.j))
    {t : Fin (box.j + box.level.val) → ℕ} (ht : t ∈ otherFactors box i) (j : Fin (box.j + box.level.val)) :
    0 < t j :=
  (box_D_pos box (i.succAbove j)).trans_le
    (coordinateSet_lower box (i.succAbove j) (Fintype.mem_piFinset.mp (mem_filter.mp ht).1 j))

private theorem otherFactors_maps_to {X : ℕ} (box : Box X) (i : Fin (box.j + box.j))
    {t : Fin (box.j + box.level.val) → ℕ} (ht : t ∈ otherFactors box i) :
    (∏ j, t j) ∈ Icc 1 (Y X / box.D i) :=
  mem_Icc.mpr ⟨prod_pos (fun j _ => otherFactors_pos box i ht j), (mem_filter.mp ht).2⟩

/-- Split off one coordinate and retain the full product cutoff in the inner interval. -/
private theorem box_val_split {X : ℕ} (box : Box X) (i : Fin (box.j + box.j)) (α : ℝ) :
    box.val α = boxSign box * ∑ t ∈ otherFactors box i,
      (∏ j, coordinateWeight box (i.succAbove j) (t j)) *
        ∑ n ∈ smoothFactors box i (∏ j, t j),
          coordinateWeight box i n * e ((n : ℝ) * (((∏ j, t j : ℕ) : ℝ) * α)) := by
  rw [box_val_eq_factors]
  congr 1
  simp_rw [mul_sum]
  rw [sum_sigma' (otherFactors box i) (fun t => smoothFactors box i (∏ j, t j))
    (fun t n => (∏ j, coordinateWeight box (i.succAbove j) (t j)) *
      (coordinateWeight box i n * e ((n : ℝ) * (((∏ j, t j : ℕ) : ℝ) * α))))]
  refine sum_nbij' (fun t => ⟨i.removeNth t, t i⟩) (fun p => i.insertNth p.2 p.1)
    ?_ ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨hcoords, hprod⟩ := mem_filter.mp ht
    have hall := Fintype.mem_piFinset.mp hcoords
    have he : (∏ j : Fin (box.j + box.j), t j) = t i * (∏ j, t (i.succAbove j)) :=
      Fin.prod_univ_succAbove (n := box.j + box.level.val) t i
    rw [he] at hprod
    have hle : box.D i * (∏ j, t (i.succAbove j)) ≤ Y X :=
      (Nat.mul_le_mul_right _ (coordinateSet_lower box i (hall i))).trans hprod
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun j => hall (i.succAbove j)), ?_⟩,
      mem_filter.mpr ⟨hall i, hprod⟩⟩
    rw [Nat.le_div_iff_mul_le (box_D_pos box i), mul_comm]
    exact hle
  · intro p hp
    obtain ⟨hother, hsmooth⟩ := mem_sigma.mp hp
    obtain ⟨hcoord, hcut⟩ := mem_filter.mp hsmooth
    let t : Fin (box.j + box.j) → ℕ := i.insertNth (α := fun _ => ℕ) p.2 p.1
    have ht0 : t i = p.2 := by simp [t]
    have htj (j : Fin (box.j + box.level.val)) : t (i.succAbove j) = p.1 j := by simp [t]
    change t ∈ _
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, ?_⟩
    · refine (Fin.forall_iff_succAbove
        (P := fun j => t j ∈ coordinateSet box j) i).mpr ⟨?_, ?_⟩
      · rwa [ht0]
      · intro j
        rw [htj]
        exact Fintype.mem_piFinset.mp (mem_filter.mp hother).1 j
    · have he : (∏ j : Fin (box.j + box.j), t j) =
          t i * (∏ j : Fin (box.j + box.level.val), t (i.succAbove j)) :=
        Fin.prod_univ_succAbove (n := box.j + box.level.val) t i
      have hrest : (∏ j : Fin (box.j + box.level.val), t (i.succAbove j)) = ∏ j, p.1 j :=
        prod_congr rfl fun j _ => htj j
      rw [he, ht0, hrest]
      exact hcut
  · intro t _
    exact Fin.insertNth_self_removeNth i t
  · intro p _
    simp
  · intro t _
    have hp : (∏ j : Fin (box.j + box.j), t j) = t i * (∏ j, t (i.succAbove j)) :=
      Fin.prod_univ_succAbove (n := box.j + box.level.val) t i
    have hw : (∏ j : Fin (box.j + box.j), coordinateWeight box j (t j)) =
        coordinateWeight box i (t i) * (∏ j, coordinateWeight box (i.succAbove j) (t (i.succAbove j))) :=
      Fin.prod_univ_succAbove (n := box.j + box.level.val) (fun j => coordinateWeight box j (t j)) i
    dsimp [Fin.removeNth]
    rw [hp, hw, Nat.cast_mul, mul_assoc (t i : ℝ)]
    ac_rfl

private theorem smoothFactors_eq_Ico {X : ℕ} (box : Box X) (i : Fin (box.j + box.j))
    (hi : box.j ≤ i.val) {k : ℕ} (hk : 0 < k) :
    smoothFactors box i k = Ico (box.D i) (min (2 * box.D i) (Y X / k + 1)) := by
  ext n
  simp only [smoothFactors, coordinateSet, J_N, mem_filter, mem_Ico, Nat.not_lt.mpr hi, false_implies,
    and_true, lt_min_iff, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hk, and_assoc]

/-- Bound the multiplicity of the product of the remaining coordinates by ordered factorizations. -/
theorem long_box_bound (hgeom : ps_interval_geom) {X : ℕ} (box : Box X)
    (i : Fin (box.j + box.j)) (hi : box.j ≤ i.val) (α : ℝ) (A : ℝ)
    (hfactor : ∀ k ∈ Icc 1 (Y X / box.D i),
      ((orderedFactorizations (box.j + box.level.val) k).card : ℝ) ≤ A) :
    ‖box.val α‖ ≤ 32 * L X ^ 8 * A *
      ∑ k ∈ Icc 1 (Y X / box.D i), geomMajorant (box.D i) ((k : ℝ) * α) := by
  let M := otherFactors box i
  let k (t : Fin (box.j + box.level.val) → ℕ) := ∏ j, t j
  let weight (t : Fin (box.j + box.level.val) → ℕ) :=
    ∏ j, coordinateWeight box (i.succAbove j) (t j)
  let E (n : ℕ) := geomMajorant (box.D i) ((n : ℝ) * α)
  let inside (n : ℕ) := ∑ q ∈ smoothFactors box i n,
    coordinateWeight box i q * e ((q : ℝ) * ((n : ℝ) * α))
  have hL : 0 ≤ L X := zero_le_one.trans (one_le_L X)
  have hsize : box.j + box.level.val ≤ 7 := by
    have h := box.level.isLt
    change box.level.val < 4 at h
    change box.level.val + 1 + box.level.val ≤ 7
    omega
  have hmaps : ∀ t ∈ M, k t ∈ Icc 1 (Y X / box.D i) := fun _ ht => otherFactors_maps_to box i ht
  have hweight {t} (ht : t ∈ M) : ‖weight t‖ ≤ L X ^ 7 := by
    have hkY : k t ≤ Y X := (mem_Icc.mp (hmaps t ht)).2.trans (Nat.div_le_self _ _)
    exact (weight_prod_le box i.succAbove t (otherFactors_pos box i ht) hkY).trans
      (pow_le_pow_right₀ (one_le_L X) hsize)
  have hinside {t} (ht : t ∈ M) : ‖inside (k t)‖ ≤ 2 * L X * E (k t) := by
    let D := box.D i
    let last := min (2 * D) (Y X / k t + 1)
    have hk0 : 0 < k t := (mem_Icc.mp (hmaps t ht)).1
    have hdiv : D ≤ Y X / k t := by
      rw [Nat.le_div_iff_mul_le hk0, mul_comm]
      exact (Nat.le_div_iff_mul_le (box_D_pos box i)).mp (mem_Icc.mp (hmaps t ht)).2
    have hlo : D ≤ last := le_min (by omega) (hdiv.trans (Nat.le_succ _))
    have hhi : last ≤ 2 * D := min_le_left _ _
    have hY : last ≤ Y X + 1 := (min_le_right _ _).trans (Nat.add_le_add_right (Nat.div_le_self _ _) _)
    dsimp [inside]
    rw [smoothFactors_eq_Ico box i hi hk0]
    exact smooth_interval_norm_le hgeom box i hi last hlo hhi hY _
  have hgroup : (∑ t ∈ M, E (k t)) ≤ A * ∑ n ∈ Icc 1 (Y X / box.D i), E n := by
    rw [← sum_fiberwise_of_maps_to' hmaps, mul_sum]
    apply sum_le_sum
    intro n hn
    rw [sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (geomMajorant_nonneg _ _)
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hfactor n hn)
    intro t ht
    exact mem_orderedFactorizations.mpr ⟨(mem_filter.mp ht).2, by have := (mem_Icc.mp hn).1; omega⟩
  rw [box_val_split box i, norm_mul]
  change ‖boxSign box‖ * ‖∑ t ∈ M, weight t * inside (k t)‖ ≤
    32 * L X ^ 8 * A * ∑ n ∈ Icc 1 (Y X / box.D i), E n
  calc
    _ ≤ 16 * ∑ t ∈ M, ‖weight t * inside (k t)‖ :=
      mul_le_mul (norm_boxSign_le box) (norm_sum_le _ _) (norm_nonneg _) (by norm_num)
    _ ≤ 16 * ∑ t ∈ M, L X ^ 7 * (2 * L X * E (k t)) := by
      apply mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by norm_num)
      intro t ht
      rw [norm_mul]
      exact mul_le_mul (hweight ht) (hinside ht) (norm_nonneg _) (pow_nonneg hL _)
    _ = 32 * L X ^ 8 * (∑ t ∈ M, E (k t)) := by
      simp_rw [← mul_assoc, ← mul_sum]
      ring
    _ ≤ _ := by
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left hgroup (show 0 ≤ 32 * L X ^ 8 by positivity)

end
end Goldbach.TypeI

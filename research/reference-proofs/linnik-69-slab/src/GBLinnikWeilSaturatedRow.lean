import GBLinnikWeilSaturatedRow0
import GBLinnikWeilSaturatedRow1
import GBLinnikWeilSaturatedRow2
import GBLinnikWeilSaturatedRow3
import GBLinnikWeilSaturatedRow4
import GBLinnikWeilSaturatedRow5
import GBLinnikWeilSaturatedRow6
import GBLinnikWeilSaturatedRow7
import GBLinnikWeilSaturatedRow8
import GBLinnikWeilSaturatedRow9
import GBLinnikWeilSaturatedRow10
import GBLinnikWeilSaturatedRow11
import GBLinnikWeilSaturatedRow12
import GBLinnikWeilSaturatedRow13
import GBLinnikWeilSaturatedRow14
import GBLinnikWeilSaturatedRow15
import GBLinnikWeilSaturatedRow16
import GBLinnikWeilSaturatedRow17
import GBLinnikWeilSaturatedRow18
import GBLinnikWeilSaturatedRow19
import GBLinnikWeilSaturatedRow20
import GBLinnikWeilSaturatedRow21
import GBLinnikWeilSaturatedRow22
import GBLinnikWeilShortBand

open Set
namespace GBLinnikWeilSaturatedRow
open GBLinnikWeilSaturatedTrial GBLinnikWeilCentralGrid
theorem all_rows (k : ℕ) (h : k < 23) : rowOK k := by
  interval_cases k
  · exact verified_row_0
  · exact verified_row_1
  · exact verified_row_2
  · exact verified_row_3
  · exact verified_row_4
  · exact verified_row_5
  · exact verified_row_6
  · exact verified_row_7
  · exact verified_row_8
  · exact verified_row_9
  · exact verified_row_10
  · exact verified_row_11
  · exact verified_row_12
  · exact verified_row_13
  · exact verified_row_14
  · exact verified_row_15
  · exact verified_row_16
  · exact verified_row_17
  · exact verified_row_18
  · exact verified_row_19
  · exact verified_row_20
  · exact verified_row_21
  · exact verified_row_22

theorem cover {t : ℝ} (h : t ∈ Icc (0:ℝ) (9/5)) :
    ∃ k < 23, t ∈ Icc (x k:ℝ) (x (k+1):ℝ) := by
  let k : ℕ := min 22 ⌊t*(25/2)⌋₊
  have hk : k ≤ 22 := min_le_left _ _
  refine ⟨k,by omega,?_,?_⟩
  · have hh := Nat.floor_le (show 0 ≤ t*(25/2) by exact mul_nonneg h.1 (by norm_num))
    have hL : (k:ℝ) ≤ (⌊t*(25/2)⌋₊:ℝ) := by exact_mod_cast min_le_right 22 ⌊t*(25/2)⌋₊
    have hk' := hL.trans hh
    unfold x
    push_cast
    apply (min_le_right _ _).trans
    linarith
  · unfold x
    push_cast
    apply le_min h.2
    by_cases H : 22 ≤ ⌊t*(25/2)⌋₊
    · have hk : k = 22 := min_eq_left H
      norm_num [hk]
      linarith only [h.2]
    · have hk : k = ⌊t*(25/2)⌋₊ := min_eq_right (le_of_lt (lt_of_not_ge H))
      rw [hk]
      have hz := Nat.lt_floor_add_one (t*(25/2))
      linarith

theorem bounded (t : ℝ) (ht : t ∈ Icc (0:ℝ) (9/5)) :
    G (18/5) t ≤ (14/100:ℝ)*W t + (11/10:ℝ)*conv (18/5) t := by
  obtain ⟨k,hk,ht'⟩ := cover ht
  have h := row_spec ht' (all_rows k hk)
  norm_num [U] at h ⊢
  exact h

theorem all_large_width (U : ℝ) (hU : (18/5:ℝ) ≤ U) (t : ℝ) :
    G U t ≤ (14/100:ℝ)*W t + (11/10:ℝ)*conv U t :=
  GBLinnikWeilShortBand.saturated_global hU (by norm_num) (by norm_num) (by norm_num) bounded t

#print axioms all_rows
#print axioms all_large_width
end GBLinnikWeilSaturatedRow

import Goldbach.DoubleSieve6MassNodes
import Mathlib.Data.List.MinMax

/-! Midpoint and relative-radius enclosures for every simplex coordinate. -/

namespace Goldbach.DS6.Finite

open Finset
open scoped Classical

/-- Check the rectangular coordinate representation and positivity. -/
def MassInput.shapeCheck (T : MassInput) (k : ℕ) : Bool :=
  decide (0 < T.unitDen ∧ T.columns.length = k) && T.columns.all fun col =>
    decide (col.length = k) && col.all (fun a => decide (0 < a))

theorem MassInput.shapeCheck_sound {T : MassInput} {k : ℕ} (h : T.shapeCheck k = true) :
    T.WellShaped k := by
  simp only [shapeCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

noncomputable section

private def column {k : ℕ} (T : MassInput) (i : Fin k) := T.columns[i.val]!

def centerNum {k : ℕ} (T : MassInput) (i : Fin k) : ℕ :=
  (column T i).min?.getD 0 + (column T i).max?.getD 0

def radiusNum {k : ℕ} (T : MassInput) (i : Fin k) : ℕ :=
  upDiv (ratioUnit * ((column T i).max?.getD 0 - (column T i).min?.getD 0)) (centerNum T i)

def MassInput.center {k : ℕ} (T : MassInput) (i : Fin k) : ℝ :=
  (centerNum T i : ℝ) / (2 * T.unitDen)

def MassInput.radius {k : ℕ} (T : MassInput) (i : Fin k) : ℝ := (radiusNum T i : ℝ) / ratioUnit

private theorem column_mem {T : MassInput} {k : ℕ} (hT : T.WellShaped k) (i : Fin k) : column T i ∈ T.columns := by
  have hi : i.val < T.columns.length := by rw [hT.columns]; exact i.isLt
  rw [column, getElem!_pos T.columns i.val hi]
  exact List.getElem_mem _

private theorem vertex_mem {T : MassInput} {k : ℕ} (hT : T.WellShaped k) (j i : Fin k) :
    (column T i).getD j.val 0 ∈ column T i := by
  have hj : j.val < (column T i).length := by rw [(hT.rows _ (column_mem hT i)).1]; exact j.isLt
  rw [List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem _

private theorem col_nonempty {T : MassInput} {k : ℕ} (hT : T.WellShaped k) (i : Fin k) :
    column T i ≠ [] := List.ne_nil_of_mem (vertex_mem hT i i)

private theorem minMax_bound {T : MassInput} {k : ℕ} (hT : T.WellShaped k) (j i : Fin k) :
    let c := column T i
    0 < c.min?.getD 0 ∧ c.min?.getD 0 ≤ c.getD j.val 0 ∧ c.getD j.val 0 ≤ c.max?.getD 0 := by
  let c := column T i
  have hmin := List.min?_eq_some_min (col_nonempty hT i)
  have hmax := List.max?_eq_some_max (col_nonempty hT i)
  change 0 < c.min?.getD 0 ∧ c.min?.getD 0 ≤ c.getD j.val 0 ∧ c.getD j.val 0 ≤ c.max?.getD 0
  rw [hmin, hmax]
  simp only [Option.getD_some]
  exact ⟨(hT.rows _ (column_mem hT i)).2 _ (List.min_mem (col_nonempty hT i)),
    List.min_le_of_mem (vertex_mem hT j i), List.le_max_of_mem (vertex_mem hT j i)⟩

theorem MassInput.center_pos {T : MassInput} {k : ℕ} (hT : T.WellShaped k) (i : Fin k) : 0 < T.center i := by
  have h := (minMax_bound hT i i).1
  have hP : 0 < centerNum T i := by unfold centerNum; omega
  unfold MassInput.center
  exact div_pos (Nat.cast_pos.mpr hP) (mul_pos (by norm_num) (Nat.cast_pos.mpr hT.unit_pos))

theorem MassInput.vertices_pos {T : MassInput} {k : ℕ} (hT : T.WellShaped k) (j i : Fin k) : 0 < T.vertices j i := by
  exact div_pos (Nat.cast_pos.mpr ((hT.rows _ (column_mem hT i)).2 _ (vertex_mem hT j i))) (Nat.cast_pos.mpr hT.unit_pos)

/-- The rounded radius contains the relative distance of every vertex from
the midpoint of that coordinate's range. -/
theorem MassInput.radius_contains {T : MassInput} {k : ℕ} (hT : T.WellShaped k) (j i : Fin k) :
    |1 - T.vertices j i / T.center i| ≤ T.radius i := by
  let c := column T i
  let lo := c.min?.getD 0
  let hi := c.max?.getD 0
  let v := c.getD j.val 0
  have hBounds : 0 < lo ∧ lo ≤ v ∧ v ≤ hi := minMax_bound hT j i
  obtain ⟨hlo, hl, hh⟩ := hBounds
  change 0 < lo at hlo
  change lo ≤ v at hl
  change v ≤ hi at hh
  have hc : 0 < centerNum T i := by change 0 < lo + hi; omega
  have hcR : (0 : ℝ) < centerNum T i := Nat.cast_pos.mpr hc
  have hU : (0 : ℝ) < T.unitDen := Nat.cast_pos.mpr hT.unit_pos
  have he : 1 - T.vertices j i / T.center i =
      ((centerNum T i : ℝ) - 2 * v) / centerNum T i := by
    change 1 - ((v : ℝ) / T.unitDen) / ((centerNum T i : ℝ) / (2*T.unitDen)) = _
    field_simp
  rw [he, abs_div, abs_of_pos hcR]
  have hbox : |(centerNum T i : ℝ) - 2*v| ≤ ((hi - lo : ℕ) : ℝ) := by
    rw [abs_le]
    have hL : (lo : ℝ) ≤ v := by exact_mod_cast hl
    have hH : (v : ℝ) ≤ hi := by exact_mod_cast hh
    rw [Nat.cast_sub (hl.trans hh)]
    change -((hi : ℝ) - lo) ≤ (↑(lo + hi : ℕ) - 2 * v) ∧
      (↑(lo + hi : ℕ) - 2 * v) ≤ (hi : ℝ) - lo
    push_cast
    exact ⟨by linarith only [hH], by linarith only [hL]⟩
  apply (div_le_div_of_nonneg_right hbox hcR.le).trans
  have hb := DS5Chambers.le_ceilDiv (a := ratioUnit * (hi-lo)) hc
  change (↑(ratioUnit * (hi-lo) : ℕ) : ℝ) / ↑(centerNum T i) ≤ (radiusNum T i : ℝ) at hb
  rw [MassInput.radius, le_div_iff₀ (by norm_num : (0 : ℝ) < ratioUnit)]
  simp only [Nat.cast_mul] at hb
  rw [mul_comm, ← mul_div_assoc]
  exact hb

theorem MassInput.ratios_eq {T : MassInput} {k : ℕ} (hT : T.WellShaped k) :
    T.ratios = List.ofFn (radiusNum (k := k) T) := by
  unfold MassInput.ratios
  have he : List.ofFn (column (k := k) T) = T.columns := by
    apply List.ext_getElem
    · simp [hT.columns]
    · intro i hi hj
      rw [List.getElem_ofFn]
      change T.columns[i]! = T.columns[i]
      exact getElem!_pos T.columns i hj
  rw [← he, List.map_ofFn]
  rfl

theorem MassInput.centers_product {T : MassInput} {k : ℕ} (hT : T.WellShaped k) :
    ∏ i : Fin k, T.center i = (T.midpoints.prod : ℝ) / (2 * T.unitDen) ^ k := by
  have he : List.ofFn (column (k := k) T) = T.columns := by
    apply List.ext_getElem
    · simp [hT.columns]
    · intro i hi hj
      rw [List.getElem_ofFn]
      change T.columns[i]! = T.columns[i]
      exact getElem!_pos T.columns i hj
  simp only [MassInput.center, prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
  unfold MassInput.midpoints
  conv_rhs => rw [← he, List.map_ofFn, List.prod_ofFn, Nat.cast_prod]
  rfl

end
end Goldbach.DS6.Finite

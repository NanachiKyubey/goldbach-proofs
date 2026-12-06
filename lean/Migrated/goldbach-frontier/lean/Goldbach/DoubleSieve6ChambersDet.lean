import Goldbach.DoubleSieve6Chambers
import Goldbach.DoubleSieve6ChambersDetCompute

/-! Relate the natural-number determinant to chart volume. -/

namespace Goldbach.DS6.Finite

open Finset MeasureTheory DS5Chambers
open DS5Score (Lanes)
open scoped Classical

@[simp] theorem laneNeg_value (a : Lanes) : (laneNeg a).value = -a.value := by
  simp [laneNeg, Lanes.value]

@[simp] theorem laneMul_value (a b : Lanes) : (laneMul a b).value = a.value * b.value := by
  simp [laneMul, Lanes.value]
  ring

@[simp] theorem laneSubNat_value (a b : ℕ) : (laneSubNat a b).value = (a : ℤ) - b := by
  simp only [laneSubNat, Lanes.value]
  rcases le_total a b with hab | hba
  · simp [Nat.sub_eq_zero_of_le hab, Nat.cast_sub hab]
  · simp [Nat.sub_eq_zero_of_le hba, Nat.cast_sub hba]

@[simp] theorem laneAbs_eq (a : Lanes) : (laneAbs a : ℝ) = |(a.value : ℝ)| := by
  rcases le_total a.neg a.pos with h | h
  · have h' : (a.neg : ℝ) ≤ a.pos := by exact_mod_cast h
    simp [laneAbs, Lanes.value, Nat.sub_eq_zero_of_le h, Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr h')]
  · have h' : (a.pos : ℝ) ≤ a.neg := by exact_mod_cast h
    simp [laneAbs, Lanes.value, Nat.sub_eq_zero_of_le h, Nat.cast_sub h, abs_of_nonpos (sub_nonpos.mpr h')]

/-- The signed arithmetic computes the determinant after the usual coercion. -/
theorem determinant_value (n : ℕ) (M : Fin n → Fin n → Lanes) :
    ((determinant n M).value : ℝ) = Matrix.det (Matrix.of fun i j => ((M i j).value : ℝ)) := by
  induction n with
  | zero => rw [Matrix.det_fin_zero]; norm_num [determinant, Lanes.value]
  | succ n ih =>
    rw [determinant, Lanes.value_sum, List.map_map, Matrix.det_succ_row_zero]
    push_cast
    simp only [List.map_map]
    rw [← List.sum_toFinset _ (List.nodup_finRange _), show (List.finRange (n + 1)).toFinset = univ by ext j; simp]
    apply sum_congr rfl
    intro j _
    dsimp only [Function.comp_def, Matrix.submatrix_apply, Matrix.of_apply]
    have hm : (Matrix.of fun i l => ((M i.succ (j.succAbove l)).value : ℝ)) =
        (Matrix.of fun i l => ((M i l).value : ℝ)).submatrix Fin.succ j.succAbove := by
      ext i l; rfl
    by_cases hz : (M 0 j).pos = (M 0 j).neg
    · simp [hz, Lanes.value]
    · rw [if_neg hz]
      by_cases hj : j.val % 2 = 0
      · have hEven : Even j.val := Nat.even_iff.mpr hj
        simp [hj, hEven.neg_one_pow, ih, hm]
      · have hOdd : Odd j.val := Nat.odd_iff.mpr (by omega)
        simp [hj, hOdd.neg_one_pow, ih, hm, neg_mul]

/-- If integer vertex coordinates all use denominator `d`, subtract the last
vertex and use the resulting integer edge matrix. -/
def vertexDiff {n : ℕ} (v : Fin (n + 1) → Fin n → ℕ) : Fin n → Fin n → Lanes :=
  fun i j => laneSubNat (v j.castSucc i) (v (Fin.last n) i)

/-- The signed determinant test and the factorial give the chart volume.
`hvol` allows any equivalent rational representation of the volume. -/
theorem volume_of_det {n d a b : ℕ} (v : Fin (n + 1) → Fin n → ℕ)
    (hd : 0 < d) (ha : 0 < a) (hvol : a * (d ^ n * n.factorial) = b * laneAbs (determinant n (vertexDiff v))) :
    volume.real (simplexHull (fun j i => (v j i : ℝ) / d)) = (a : ℝ) / b := by
  have hb : 0 < b := by
    by_contra! h
    have : 0 < a * (d ^ n * n.factorial) := by positivity
    have hb0 : b = 0 := by omega
    exact (ne_of_gt this) (by simpa only [hb0, zero_mul] using hvol)
  let verts : Fin (n + 1) → Fin n → ℝ := fun j i => (v j i : ℝ) / d
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => ((vertexDiff v i j).value : ℝ)
  have he : vertexMatrix verts (Fin.last n) = (d : ℝ)⁻¹ • M := by
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul]
    simp [vertexMatrix, verts, M, vertexDiff, div_eq_mul_inv]
    ring
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hn : (determinant n (vertexDiff v)).value ≠ 0 := by
    intro h0
    have ht := laneAbs_eq (determinant n (vertexDiff v))
    rw [h0, Int.cast_zero, abs_zero] at ht
    have hh : laneAbs (determinant n (vertexDiff v)) = 0 := by exact_mod_cast ht
    have : 0 < a * (d ^ n * n.factorial) := by positivity
    rw [hh, mul_zero] at hvol
    omega
  have hs : (vertexMatrix verts (Fin.last n)).det ≠ 0 := by
    rw [he, Matrix.det_smul, Fintype.card_fin, ← determinant_value]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hdR.ne')) (by exact_mod_cast hn)
  rw [simplexHull_volume verts _ hs, he, Matrix.det_smul, Fintype.card_fin, ← determinant_value,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ (d : ℝ)⁻¹ ^ n), ← laneAbs_eq, inv_pow]
  have hc : (a : ℝ) * ((d : ℝ) ^ n * n.factorial) = b * laneAbs (determinant n (vertexDiff v)) := by
    exact_mod_cast hvol
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hf : (0 : ℝ) < n.factorial := by positivity
  field_simp
  nlinarith only [hc]

end Goldbach.DS6.Finite

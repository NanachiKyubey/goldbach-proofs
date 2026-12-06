import Goldbach.DoubleSieve6ChambersRoot
import Mathlib.LinearAlgebra.Matrix.Block

/-! Exact sorted-chart volume of the initial simplex. -/

namespace Goldbach.DS6.Finite

open Finset MeasureTheory DS5Chambers
open scoped Classical

noncomputable section

private theorem tail_prod_factorial (n : ℕ) : (∏ j : Fin n, ((n+1) - j.val)) = (n+1).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Nat.factorial_succ, ← ih]
    simp only [Fin.val_zero, Nat.sub_zero]
    congr 1
    apply prod_congr rfl
    intro j _
    simp

/-- This is the expected volume in the frozen sorted chart. The extra
factorial is the exact ordered volume factor. -/
theorem sortedSlice_volume {n : ℕ} (t : ℚ) (ht : ((n+1 : ℕ) : ℝ) * (t : ℝ) < 1) :
    volume.real (sortedSlice t n) = (1 - ((n+1 : ℕ) : ℝ) * (t : ℝ)) ^ n / ((n+1).factorial * n.factorial : ℕ) := by
  let k := n+1
  let a : ℝ := 1 - (k : ℝ) * (t : ℝ)
  let v := fun j (i : Fin n) => rootCoordinates k (t : ℝ) j i.castSucc
  let M := vertexMatrix v (Fin.last n)
  have ha : 0 < a := sub_pos.mpr ht
  have hM (i j : Fin n) : M i j = if j ≤ i then a / (k - j.val : ℕ) else 0 := by
    have hlast : ¬ Fin.last n ≤ i.castSucc := by simp [Fin.le_def]
    change rootCoordinates k (t : ℝ) ((Fin.last n).succAbove j) i.castSucc -
      rootCoordinates k (t : ℝ) (Fin.last n) i.castSucc = _
    rw [Fin.succAbove_last]
    simp only [rootCoordinates, hlast, if_false, add_zero, Fin.val_castSucc]
    by_cases h : j ≤ i
    · have hcast : j.castSucc ≤ i.castSucc := h
      rw [if_pos h, if_pos hcast]
      simp [a]
    · have hcast : ¬ j.castSucc ≤ i.castSucc := h
      rw [if_neg h, if_neg hcast]
      simp
  have htri : M.IsLowerTriangular := by
    intro i j h
    change i < j at h
    rw [hM, if_neg (not_le_of_gt h)]
  have hdet : M.det = a^n / ((n+1).factorial : ℝ) := by
    rw [Matrix.det_of_isLowerTriangular M htri]
    simp only [hM, le_refl, if_true, prod_div_distrib, prod_const, card_univ, Fintype.card_fin, ← Nat.cast_prod,
      tail_prod_factorial, k]
  have hp : 0 < M.det := by rw [hdet]; positivity
  rw [sortedSlice_eq_root t ht]
  change volume.real (simplexHull v) = _
  rw [simplexHull_volume v _ hp.ne', abs_of_pos hp, hdet]
  push_cast
  rw [div_div]
  simp [a, k]

end
end Goldbach.DS6.Finite

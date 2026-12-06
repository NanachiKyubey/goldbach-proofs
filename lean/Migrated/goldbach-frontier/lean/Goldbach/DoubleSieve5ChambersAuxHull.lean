import Goldbach.DoubleSieve5ChambersAuxAffine
import Goldbach.DoubleSieve5ChambersAuxCut

/-! Volume and first moments of the simplices specified by their vertices. -/

namespace Goldbach.DS5Chambers

open Finset MeasureTheory Set
open scoped Classical

noncomputable section

/-- Columns are the differences from the selected pivot vertex. -/
def vertexMatrix {n : ℕ} (v : Fin (n + 1) → Fin n → ℝ) (p : Fin (n + 1)) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => v (p.succAbove j) i - v p i

private theorem vertexMap_apply {n : ℕ} (v : Fin (n + 1) → Fin n → ℝ) (p : Fin (n + 1))
    (x : Fin n → ℝ) (l : Fin n) :
    ((vertexMatrix v p).toLin' x) l = ∑ j, (v (p.succAbove j) l - v p l) * x j := by
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, vertexMatrix]

private theorem vertexMap_weights {n : ℕ} (v : Fin (n + 1) → Fin n → ℝ) (p : Fin (n + 1))
    (w : Fin (n + 1) → ℝ) (hw : ∑ i, w i = 1) (l : Fin n) :
    ((vertexMatrix v p).toLin' (w ∘ p.succAbove) + v p) l = ∑ i, w i * v i l := by
  rw [Fin.sum_univ_succAbove (fun i => w i * v i l) p, Fin.sum_univ_succAbove w p] at *
  simp only [Pi.add_apply, vertexMap_apply, Function.comp_apply, sub_mul, sum_sub_distrib,
    ← mul_sum]
  rw [show (∑ i : Fin n, w (p.succAbove i)) = 1 - w p by linarith]
  have h : (∑ i : Fin n, v (p.succAbove i) l * w (p.succAbove i)) =
      ∑ i : Fin n, w (p.succAbove i) * v (p.succAbove i) l := sum_congr rfl fun _ _ => mul_comm _ _
  rw [h]
  ring

/-- Barycentric hull and affine-image presentations of the same simplex. -/
theorem simplexHull_affine {n : ℕ} (v : Fin (n + 1) → Fin n → ℝ) (p : Fin (n + 1)) :
    simplexHull v = (fun x => (vertexMatrix v p).toLin' x + v p) '' positiveSimplex n 1 := by
  ext y
  constructor
  · rintro ⟨w, hw, hsum, hy⟩
    have hh := hsum
    rw [Fin.sum_univ_succAbove w p] at hh
    have hx : w ∘ p.succAbove ∈ positiveSimplex n 1 := by
      have hle : (∑ j, w (p.succAbove j)) ≤ 1 := by linarith [hw p]
      exact ⟨fun j => hw _, hle⟩
    refine ⟨w ∘ p.succAbove, hx, ?_⟩
    funext l
    change ((vertexMatrix v p).toLin' (w ∘ p.succAbove) + v p) l = y l
    rw [vertexMap_weights v p w hsum, hy l]
  · rintro ⟨x, hx, rfl⟩
    let w : Fin (n + 1) → ℝ := p.insertNth (α := fun _ => ℝ) (1 - ∑ i, x i) x
    have hsum : ∑ j, w j = 1 := by
      rw [Fin.sum_univ_succAbove w p]
      simp [w]
    have hnonneg (i : Fin (n + 1)) : 0 ≤ w i := by
      by_cases h : i = p
      · subst i
        simpa [w] using hx.2
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq h
        simpa [w] using hx.1 j
    have he : w ∘ p.succAbove = x := funext fun j => by simp [w]
    refine ⟨w, hnonneg, hsum, fun l => ?_⟩
    rw [← vertexMap_weights v p w hsum, he]

/-- Volume in the free coordinates, expressed as a determinant of the
actual vertex differences. -/
theorem simplexHull_volume {n : ℕ} (v : Fin (n + 1) → Fin n → ℝ) (p : Fin (n + 1))
    (hv : (vertexMatrix v p).det ≠ 0) :
    volume.real (simplexHull v) = |(vertexMatrix v p).det| / n.factorial := by
  rw [simplexHull_affine v p]
  simpa only [LinearMap.det_toLin'] using
    affine_simplex_volume (vertexMatrix v p).toLin' (v p) (by simpa only [LinearMap.det_toLin'] using hv)

/-- The first moment of a coordinate is the volume times the average of its
values at the vertices. -/
theorem simplexHull_first {n : ℕ} (v : Fin (n + 1) → Fin n → ℝ) (p : Fin (n + 1))
    (hv : (vertexMatrix v p).det ≠ 0) (l : Fin n) :
    (∫ x in simplexHull v, x l) = |(vertexMatrix v p).det| *
      ((∑ j, v j l) / ((n + 1).factorial : ℝ)) := by
  rw [simplexHull_affine v p]
  have h := affine_simplex_first (vertexMatrix v p).toLin' (v p)
    (by simpa only [LinearMap.det_toLin'] using hv) (fun x => x l) (v p l)
    (fun j => v (p.succAbove j) l - v p l) (fun x => by
      simp only [Pi.add_apply, vertexMap_apply]
      ring)
  rw [LinearMap.det_toLin'] at h
  rw [h, Fin.sum_univ_succAbove (fun j => v j l) p]
  congr 1
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp
  ring

/-- Replacing vertex `j` by the interior point at fraction `t` along the
edge from `i` to `j` multiplies the volume by `t`. -/
theorem simplexHull_edge_volume {n : ℕ} (v : Fin (n + 1) → Fin n → ℝ)
    {i j : Fin (n + 1)} (hij : i ≠ j) {t : ℝ} (ht : 0 < t)
    (hv : (vertexMatrix v i).det ≠ 0) :
    volume.real (simplexHull (Function.update v j (edgePoint v i j t))) =
      t * volume.real (simplexHull v) := by
  obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq hij.symm
  let M := vertexMatrix v i
  let v' := Function.update v j (edgePoint v i j t)
  have hM : vertexMatrix v' i = M.updateCol z (t • fun l => M l z) := by
    ext a b
    by_cases he : b = z
    · subst b
      rw [Matrix.updateCol_self]
      simp only [vertexMatrix, v', hz, Function.update_self, Function.update_of_ne hij,
        Pi.smul_apply, smul_eq_mul, edgePoint, M]
      ring
    · rw [Matrix.updateCol_ne he]
      have hne : i.succAbove b ≠ j := by
        rw [← hz]
        exact fun h => he (Fin.succAbove_right_injective h)
      simp only [vertexMatrix, v', Function.update_of_ne hne, Function.update_of_ne hij, M]
  have hdet : (vertexMatrix v' i).det = t * M.det := by
    rw [hM, Matrix.det_updateCol_smul, Matrix.updateCol_eq_self]
  rw [simplexHull_volume v' i (by rw [hdet]; exact mul_ne_zero ht.ne' hv),
    simplexHull_volume v i hv, hdet, abs_mul, abs_of_pos ht, mul_div_assoc]

end

end Goldbach.DS5Chambers

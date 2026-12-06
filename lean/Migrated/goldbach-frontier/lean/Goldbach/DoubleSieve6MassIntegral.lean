import Goldbach.DoubleSieve6MassApprox
import Goldbach.DoubleSieve6MassGeometry
import Goldbach.DoubleSieve6FiniteMean

/-! The affine substitution between barycentric cubature and the frozen chart. -/

namespace Goldbach.DS6.Finite

open Finset MeasureTheory DS5Chambers
open scoped Classical

noncomputable section

private theorem affineChart_eq {n : ℕ} (v : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hs : ∀ j, ∑ i, v j i = 1) (x : Fin n → ℝ) :
    DS5Plan.closeSlice ((vertexMatrix (fun j (i : Fin n) => v j i.castSucc) (Fin.last n)).toLin' x +
        fun i => v (Fin.last n) i.castSucc) = affineCoord v (fillSimplex 1 x) := by
  have hw : ∑ j, fillSimplex 1 x j = 1 := by
    rw [Fin.sum_univ_castSucc]
    simp [fillSimplex]
  have hy : ∑ i, affineCoord v (fillSimplex 1 x) i = 1 := by
    unfold affineCoord
    rw [sum_comm]
    simp_rw [← mul_sum, hs, mul_one]
    exact hw
  rw [← closeSlice_recover hy]
  congr 1
  funext i
  simp only [affineCoord, Fin.sum_univ_castSucc, fillSimplex, Fin.lastCases_last,
    Fin.lastCases_castSucc, Pi.add_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    vertexMatrix, Fin.succAbove_last, sub_mul, sum_sub_distrib, ← mul_sum]
  simp_rw [mul_comm (v _ _) (x _)]
  ring

/-- The checked cubature mean uses ordinary product Lebesgue measure in the
eliminated coordinates, with Jacobian exactly the chart volume. -/
theorem simplex_density_integral {n : ℕ} (v : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hs : ∀ j, ∑ i, v j i = 1)
    (hdet : (vertexMatrix (fun j (i : Fin n) => v j i.castSucc) (Fin.last n)).det ≠ 0) :
    (∫ x in simplexHull (fun j (i : Fin n) => v j i.castSucc), density x) =
      volume.real (simplexHull (fun j (i : Fin n) => v j i.castSucc)) * barycentricMean (baryDensity v) := by
  let u := fun j (i : Fin n) => v j i.castSucc
  let M := vertexMatrix u (Fin.last n)
  have hM : LinearMap.det M.toLin' ≠ 0 := by simpa only [LinearMap.det_toLin'] using hdet
  have hv := simplexHull_volume u (Fin.last n) hdet
  change (∫ x in simplexHull u, density x) = _
  rw [hv]
  conv_lhs => rw [simplexHull_affine u (Fin.last n)]
  rw [integral_affine_image M.toLin' (u (Fin.last n)) hM
    (isClosed_positiveSimplex n 1).measurableSet, LinearMap.det_toLin']
  simp only [density, baryDensity, show ∀ x, DS5Plan.closeSlice (M.toLin' x + u (Fin.last n)) =
    affineCoord v (fillSimplex 1 x) from affineChart_eq v hs, barycentricMean]
  field_simp
  simp [M, mul_comm]

end
end Goldbach.DS6.Finite

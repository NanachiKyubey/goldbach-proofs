import Goldbach.DoubleSieve6ChambersPartition
import Goldbach.DoubleSieve6FiniteNet

/-! Integrate the chamber scores with the directed mass bounds. -/

namespace Goldbach.DS6.Finite

open Finset Set MeasureTheory
open scoped Classical Function

noncomputable section

def density {n : ℕ} (x : Fin n → ℝ) : ℝ := (∏ i, DS5Plan.closeSlice x i)⁻¹

private theorem continuous_closeSlice {n : ℕ} (i : Fin (n + 1)) :
    Continuous (fun x : Fin n → ℝ => DS5Plan.closeSlice x i) := by
  refine Fin.lastCases (motive := fun i => Continuous (fun x : Fin n → ℝ => DS5Plan.closeSlice x i)) ?_ (fun j => ?_) i
  · simp only [DS5Plan.closeSlice, Fin.lastCases_last]
    fun_prop
  · simp only [DS5Plan.closeSlice, Fin.lastCases_castSucc]
    fun_prop

theorem integrable_density {n : ℕ} {t : ℚ} (ht : 0 < (t : ℝ))
    {E : Set (Fin n → ℝ)} (hc : IsCompact E) (hsub : E ⊆ sortedSlice t n) : IntegrableOn density E := by
  have hp : Continuous (fun x : Fin n → ℝ => ∏ i, DS5Plan.closeSlice x i) :=
    continuous_finsetProd _ fun i _ => continuous_closeSlice i
  exact (hp.continuousOn.inv₀ (fun x hx => (prod_pos fun i _ => ht.trans_le ((hsub hx).2 i)).ne')).integrableOn_compact hc

/-- A constant score on a simplex contributes its signed score times mass.
The open-wall agreement is enough because all omitted walls have zero volume. -/
theorem simplex_integral_const {n : ℕ} (hn : 1 ≤ n) {g : Grid} {t : ℚ} (hg : g.Valid t)
    (T : Simplex n) (hsub : T.hull g ⊆ sortedSlice t n) (f : RoughType → ℝ) (c : ℝ)
    (h : ∀ x ∈ T.hull g, g.openType (.composite (n + 1) (DS5Plan.closeSlice x)) →
      f (.composite (n + 1) (DS5Plan.closeSlice x)) = c) :
    (∫ x in T.hull g, f (.composite (n + 1) (DS5Plan.closeSlice x)) / ∏ i, DS5Plan.closeSlice x i) =
      (∫ x in T.hull g, density x) * c := by
  have hae := (openType_ae hn hg).filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  have hE := (compact_simplexHull (T.free g)).isClosed.measurableSet
  have hm := ae_restrict_mem (μ := volume) hE
  calc
    _ = ∫ x in T.hull g, c * density x := by
      apply integral_congr_ae
      filter_upwards [hae, hm] with x hx hx'
      rw [h x hx' hx, density, div_eq_mul_inv]
    _ = _ := by rw [integral_const_mul, mul_comm]

/-- Signed integration over a finite simplex partition. -/
theorem degree_mean_from_cells {ι : Type} [Fintype ι] {n : ℕ} (hn : 1 ≤ n)
    {g : Grid} {t : ℚ} (hg : g.Valid t) (ht : 0 < (t : ℝ))
    (T : ι → Simplex n) (hsub : ∀ i, (T i).hull g ⊆ sortedSlice t n)
    (hdisj : Pairwise (AEDisjoint volume on (fun i => (T i).hull g)))
    (hcover : (⋃ i, (T i).hull g) = sortedSlice t n) (f : RoughType → ℝ) (c : ι → ℝ)
    (h : ∀ i x, x ∈ (T i).hull g → g.openType (.composite (n + 1) (DS5Plan.closeSlice x)) →
      f (.composite (n + 1) (DS5Plan.closeSlice x)) = c i) :
    (∫ x in sortedSlice t n, f (.composite (n + 1) (DS5Plan.closeSlice x)) /
      ∏ i, DS5Plan.closeSlice x i) = ∑ j, (∫ x in (T j).hull g, density x) * c j := by
  have hc (i : ι) : IsCompact ((T i).hull g) := compact_simplexHull ((T i).free g)
  rw [← hcover, Measure.restrict_iUnion_ae hdisj (fun i => (hc i).isClosed.measurableSet.nullMeasurableSet),
    Measure.sum_fintype, integral_finsetSum_measure]
  · exact sum_congr rfl fun j _ => simplex_integral_const hn hg (T j) (hsub j) f (c j) (h j)
  · intro j _
    refine ((integrable_density ht (hc j) (hsub j)).const_mul (c j)).congr ?_
    have hae := (openType_ae hn hg).filter_mono (ae_mono (Measure.restrict_mono (hsub j) le_rfl))
    filter_upwards [hae, ae_restrict_mem (hc j).isClosed.measurableSet] with x hx hx'
    rw [h j x hx' hx, density, div_eq_mul_inv]

end
end Goldbach.DS6.Finite

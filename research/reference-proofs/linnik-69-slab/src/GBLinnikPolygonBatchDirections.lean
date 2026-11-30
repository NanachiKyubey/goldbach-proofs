import GBLinnikPolygonBatchOdd
import Mathlib.MeasureTheory.Measure.Real
open MeasureTheory Set
namespace GBLinnikPolygon.Batch
open Enclosure Rational GBLinnikPolygon.Shell GBLinnikSlabs GBLinnikWeights GBLinnikCircle
open GBLinnikMajorAnalyticCompactPrimePower

def weightNumerators : Array ℕ :=
  #[350,220,160,80,35,12,3,1,1,1,1,1,2,6,15,6,2,1,1,1,1,1,3,12,35,80,160,220]
def probabilityWeightQ (i : Fin 28) : ℚ := (weightNumerators[i.val]!:ℚ)/1411
theorem probabilityWeightQ_sum : (∑ i : Fin 28, probabilityWeightQ i) = 1 := by decide +kernel
noncomputable def probabilityWeight (i : Fin 28) : ℝ := (probabilityWeightQ i : ℝ)
theorem probabilityWeight_sum : (∑ i : Fin 28, probabilityWeight i) = 1 := by
  simpa [probabilityWeight] using congrArg (fun a : ℚ => (a:ℝ)) probabilityWeightQ_sum

def directionBad (N : ℕ) (a : Layer) (i : Fin 28) : Set ℝ :=
  {t | let z := shiftSpectrum (slab N) t
       (a.hs i).real.c < eval (a.hs i).real ⟨z.re,z.im⟩}
theorem bad_eq_directions (N : ℕ) (r : Array Layer) (j : ℕ) (hj : j < r.size) :
    bad N r.size j (fun k => r[k]!.hs) = ⋃ i : Fin 28, directionBad N r[j]! i := by
  ext t
  simp only [bad,hj,ite_true,mem_ofPred_eq,mem_iUnion,directionBad,inside]
  push Not
  rfl

theorem combine_directions (N : ℕ) (r : Array Layer) (j : ℕ) (hj : j < r.size)
    (L : ℝ) (M : Set ℝ) (ε : ℝ)
    (h : ∀ i, (volume ((Ioc (-L) (1-L) \ M) ∩ directionBad N r[j]! i)).toReal ≤
      ε * probabilityWeight i) :
    (volume ((Ioc (-L) (1-L) \ M) ∩ bad N r.size j (fun k => r[k]!.hs))).toReal ≤ ε := by
  let I := Ioc (-L) (1-L) \ M
  let μ := volume.restrict I
  have hr : (OddPeriod.measure L).restrict I = μ :=
    Measure.restrict_restrict_of_subset sdiff_subset
  let hfin : IsFiniteMeasure μ := hr ▸ inferInstance
  have hD (i : Fin 28) : MeasurableSet (directionBad N r[j]! i) := by
    unfold directionBad
    apply IsOpen.measurableSet
    apply isOpen_lt continuous_const
    have hc := shiftSpectrum_cont (slab N)
    unfold eval
    simp only
    fun_prop
  have hInt : ∀ i, μ.real (directionBad N r[j]! i) ≤ ε * probabilityWeight i := by
    intro i
    simpa [measureReal_def, μ,Measure.restrict_apply (hD i),Set.inter_comm] using h i
  have h0 := measureReal_iUnion_fintype_le (μ := μ) (fun i : Fin 28 => directionBad N r[j]! i)
  have hu := h0.trans (Finset.sum_le_sum fun i _ => hInt i)
  rw [← Finset.mul_sum,probabilityWeight_sum,mul_one] at hu
  have hmeas := bad_measurable N r.size j (fun k => r[k]!.hs)
  rw [bad_eq_directions N r j hj] at hmeas
  simpa [bad_eq_directions N r j hj,measureReal_def,μ,Measure.restrict_apply hmeas,Set.inter_comm] using hu

end GBLinnikPolygon.Batch
#print axioms GBLinnikPolygon.Batch.combine_directions

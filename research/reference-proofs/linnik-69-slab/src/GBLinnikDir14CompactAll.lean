import GBLinnikDir14CompactScalarAll
import GBLinnikDir14CompactMoment0
import GBLinnikDir14CompactMoment1
import GBLinnikDir14CompactMoment2
import GBLinnikDir14CompactMoment3
open MeasureTheory Set
namespace GBLinnikDir14.Compact
open GBLinnikDir14
open GBLinnikPolygon.Batch
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem tableK_range (i : Fin 104) : 71≤tableK i ∧ tableK i≤139 := by
  have h : ∀ j : Fin 104, 71≤tableK j ∧ tableK j≤139 := by decide +kernel
  exact h i

theorem q14_all (N : ℕ) (i : Fin 104) (hL : GBLinnikSlabs.slab N=tableK i)
    (A : ℝ) (M : Set ℝ) (hM : MeasurableSet M) (j : Fin (certifiedAt i).layers.size) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certifiedAt i).layers[j.val]! d)).toReal ≤
      (epsilon i j.val:ℝ)*probabilityWeight d := by
  have hk := tableK_range i
  apply all_dir14_from_moments N i (by omega) hL A M hM _ j
  intro q
  fin_cases q
  · exact R0.moment _ hk.1 hk.2
  · exact R1.moment _ hk.1 hk.2
  · exact R2.moment _ hk.1 hk.2
  · exact R3.moment _ hk.1 hk.2
end GBLinnikDir14.Compact
#print axioms GBLinnikDir14.Compact.q14_all

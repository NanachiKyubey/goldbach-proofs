import GBLinnikDir13All
import GBLinnikPolygonCaseIndex
import GBLinnikTableInterface

open Set MeasureTheory GBLinnikPolygon.Batch GBLinnikSlabs
open GBLinnikTableArithmetic GBLinnikTableInterface GBLinnikTable
namespace GBLinnikDir13.Archive
open GBLinnikDir13

theorem classifier (N : ℕ) (c : Cell) (hc : admissibleCell N c)
    (j : ℕ) (hj : j<(certifiedAt (archiveIndex c hc.1)).layers.size)
    (A : ℝ) (M : Set ℝ) (hM : MeasurableSet M) :
    let a := certifiedAt (archiveIndex c hc.1)
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N a.layers[j]! d13)).toReal ≤
      (a.eps[j]!:ℝ)*probabilityWeight d13 := by
  let i := archiveIndex c hc.1
  have hL : slab N=Ktable i :=
    hc.2.1.symm.trans (congrArg Cell.L (archiveIndex_spec c hc.1).1).symm
  simpa only [i,epsAt] using q13_all N i hL A M hM ⟨j,hj⟩

end GBLinnikDir13.Archive
#print axioms GBLinnikDir13.Archive.classifier

import GBLinnikDir14CompactAll
import GBLinnikPolygonCaseIndex
import GBLinnikTableInterface

open Set MeasureTheory GBLinnikPolygon.Batch GBLinnikSlabs
open GBLinnikTableArithmetic GBLinnikTableInterface GBLinnikTable
namespace GBLinnikDir14.Compact
open GBLinnikDir14

theorem classifier (N : ℕ) (c : Cell) (hc : admissibleCell N c)
    (j : ℕ) (hj : j<(certifiedAt (archiveIndex c hc.1)).layers.size)
    (A : ℝ) (M : Set ℝ) (hM : MeasurableSet M) :
    let a := certifiedAt (archiveIndex c hc.1)
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N a.layers[j]! d)).toReal ≤
      (a.eps[j]!:ℝ)*probabilityWeight d := by
  let i := archiveIndex c hc.1
  have hL : slab N=tableK i :=
    hc.2.1.symm.trans (congrArg Cell.L (archiveIndex_spec c hc.1).1).symm
  simpa only [i,epsilon] using q14_all N i hL A M hM ⟨j,hj⟩

end GBLinnikDir14.Compact
#print axioms GBLinnikDir14.Compact.classifier

import GBLinnikHighQ4ActualAllSharded
import GBLinnikHighQ4WideChain0
import GBLinnikHighQ4WideChain1
import GBLinnikShortQ4All

open Set MeasureTheory
namespace GBLinnikDirection4
open GBLinnikSlabs GBLinnikPolygon.Batch GBLinnikTable GBLinnikTableInterface
open GBLinnikActualGuardTransport GBLinnikRootPolygonBridge GBLinnikHighQ4

theorem high_moments : MomentCaps := by
  intro L h0 h1 k hu
  fin_cases k
  · exact moments0 L h0 h1
  · exact moments1 L h0 h1

theorem actual_all {N : ℕ} {c : Cell} (hc : admissibleCell N c)
    (j : ℕ) (hj : j<(certifiedAt (archiveIndex c hc.1)).layers.size) :
    let z := archiveIndex c hc.1
    (volume (domain N (pairAt z) ∩ directionBad N (certifiedAt z).layers[j]! 4)).toReal ≤
      ((certifiedAt z).eps[j]!:ℝ)*probabilityWeight 4 := by
  by_cases h : slab N≤85
  · exact GBLinnikShortQ4.actual_short hc h j hj
  · exact actual_high_of_moments high_moments hc (by omega) j hj

#print axioms actual_all
end GBLinnikDirection4

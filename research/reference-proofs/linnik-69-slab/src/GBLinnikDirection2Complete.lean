import GBLinnikHighQ2ActualAllSharded
import GBLinnikHighQ2WideChain0
import GBLinnikHighQ2WideChain1
import GBLinnikShortQ2All

open Set MeasureTheory
namespace GBLinnikDirection2
open GBLinnikSlabs GBLinnikPolygon.Batch GBLinnikTable GBLinnikTableInterface
open GBLinnikActualGuardTransport GBLinnikRootPolygonBridge GBLinnikHighQ2

theorem high_moments : MomentCaps := by
  intro L h0 h1 k hu
  fin_cases k
  · exact moments0 L h0 h1
  · exact moments1 L h0 (hu.resolve_left (by decide))

theorem actual_all {N : ℕ} {c : Cell} (hc : admissibleCell N c)
    (j : ℕ) (hj : j<(certifiedAt (archiveIndex c hc.1)).layers.size) :
    let z := archiveIndex c hc.1
    (volume (domain N (pairAt z) ∩ directionBad N (certifiedAt z).layers[j]! 2)).toReal ≤
      ((certifiedAt z).eps[j]!:ℝ)*probabilityWeight 2 := by
  by_cases h : slab N≤85
  · exact GBLinnikShortQ2.actual_short hc h j hj
  · exact actual_high_of_moments high_moments hc (by omega) j hj

#print axioms actual_all
end GBLinnikDirection2

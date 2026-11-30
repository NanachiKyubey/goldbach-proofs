import GBLinnikShortQ1All
import GBLinnikHighQ1Complete

open Set MeasureTheory GBLinnikSlabs GBLinnikPolygon.Batch GBLinnikTableArithmetic
open GBLinnikActualGuardTransport GBLinnikRootPolygonBridge GBLinnikTable GBLinnikTableInterface

namespace GBLinnikActualHighShortQ1
theorem actual {N : ℕ} {c : Cell} (hc : admissibleCell N c)
    (j : ℕ) (hj : j<(certifiedAt (archiveIndex c hc.1)).layers.size) :
    let a := archiveIndex c hc.1
    (volume (domain N (pairAt a) ∩ directionBad N (certifiedAt a).layers[j]! 1)).toReal ≤
      ((certifiedAt a).eps[j]!:ℝ)*probabilityWeight 1 := by
  by_cases hK : slab N≤85
  · exact GBLinnikShortQ1Core.actual_short_all N c hc hK j hj
  · exact GBLinnikHighQ1.actual_high hc (by omega) j hj
end GBLinnikActualHighShortQ1
#print axioms GBLinnikActualHighShortQ1.actual

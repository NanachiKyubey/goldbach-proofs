import GBLinnikHighQ5Archive
import GBLinnikHighQ5Chain0
import GBLinnikHighQ5Chain1
import GBLinnikHighQ5Chain2
namespace GBLinnikHighQ5
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikHighQ5Actual GBLinnikGateFree GBLinnikPolygon.Batch
open Set MeasureTheory GBLinnikSlabs
open GBLinnikTableArithmetic GBLinnikTable GBLinnikTableInterface GBLinnikRootPolygonBridge
open GBLinnikActualGuardTransport GBLinnikOverlayFinalGateway GBLinnikOuterActual

theorem exactMoments : MomentCaps := by
  intro L lo hi q h
  fin_cases q
  · exact moment0 L lo hi
  · exact moment1 L lo hi
  · exact moment2 L lo (h.resolve_left (by decide))

theorem actual_high {N : ℕ} {c : Cell} (hc : admissibleCell N c)
    (hG : 86≤slab N) (j : ℕ) (hj : j<(certifiedAt (archiveIndex c hc.1)).layers.size) :
    let z := archiveIndex c hc.1
    (volume (domain N (pairAt z) ∩ directionBad N (certifiedAt z).layers[j]! 5)).toReal ≤
      ((certifiedAt z).eps[j]!:ℝ)*probabilityWeight 5 :=
  actual_high_of_moments exactMoments hc hG j hj

#print axioms actual_high

end GBLinnikHighQ5

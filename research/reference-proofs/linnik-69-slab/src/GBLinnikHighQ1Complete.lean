import GBLinnikHighQ1ActualAll
import GBLinnikHighQ1Chain0
import GBLinnikHighQ1Chain1

namespace GBLinnikHighQ1
open GBLinnikHighQ1Actual GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
open GBLinnikTableArithmetic GBLinnikTable GBLinnikTableInterface GBLinnikRootPolygonBridge
open GBLinnikActualGuardTransport GBLinnikOverlayFinalGateway GBLinnikOuterActual MeasureTheory

theorem checked_moments : MomentCaps := by
  intro L h0 h1 tilt hk
  fin_cases tilt
  · exact moments0 L h0 h1
  · exact moments1 L h0 (hk.resolve_left (by decide))

theorem actual_high {N : ℕ} {c : Cell} (hc : admissibleCell N c)
    (hG : 86≤slab N) (j : ℕ) (hj : j<(certifiedAt (archiveIndex c hc.1)).layers.size) :
    let z := archiveIndex c hc.1
    (volume (domain N (pairAt z) ∩ directionBad N (certifiedAt z).layers[j]! 1)).toReal ≤
      ((certifiedAt z).eps[j]!:ℝ)*probabilityWeight 1 :=
  actual_high_of_moments checked_moments hc hG j hj

end GBLinnikHighQ1
#print axioms GBLinnikHighQ1.actual_high

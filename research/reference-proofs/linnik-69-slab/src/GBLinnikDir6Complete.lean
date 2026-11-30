import GBLinnikDir6Union
import GBLinnikDir6ShortAll

open Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikSlabs GBLinnikPolygon.Batch GBLinnikShortDirection
open GBLinnikGateFree GBLinnikActualGuardTransport GBLinnikDyadicPaddedCaps GBLinnikDyadicFinalCharge
open GBLinnikTable GBLinnikTableArithmetic GBLinnikTableInterface GBLinnikTransfer
open GBLinnikMajorAnalyticCompactRowsCharge GBLinnikRootPolygonBridge GBLinnikMajorAnalyticCompactEndpointCaps
set_option maxRecDepth 100000
set_option maxHeartbeats 300000

/-- The q=6 directional cutoff for every admissible frozen archive cell. -/
theorem actual_q6 {N : ℕ} {c : Cell} (hc : admissibleCell N c)
    (j : ℕ) (hj : j<(certifiedAt (archiveIndex c hc.1)).layers.size) :
    let z := archiveIndex c hc.1
    (volume (domain N (pairAt z) ∩ directionBad N (certifiedAt z).layers[j]! direction)).toReal ≤
      ((certifiedAt z).eps[j]!:ℝ)*probabilityWeight direction := by
  apply actual_q6_of_short _ hc j hj
  intro N c hc hL j hj
  exact GBLinnikDir6ShortCore.actual_short hc hL j hj
end GBLinnikDir6
#print axioms GBLinnikDir6.actual_q6

import GBLinnikDir6HighAll
import GBLinnikActualGuardTransport
import GBLinnikShortGateFreeCommon
import GBLinnikRootPolygonBridge

open Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikSlabs GBLinnikPolygon.Batch GBLinnikShortDirection
open GBLinnikGateFree GBLinnikActualGuardTransport GBLinnikDyadicPaddedCaps GBLinnikDyadicFinalCharge
open GBLinnikTable GBLinnikTableArithmetic GBLinnikTableInterface GBLinnikTransfer
open GBLinnikMajorAnalyticCompactRowsCharge GBLinnikRootPolygonBridge GBLinnikMajorAnalyticCompactEndpointCaps
set_option maxRecDepth 100000
set_option maxHeartbeats 400000

theorem actual_q6_of_short
    (hShort : ∀ {N : ℕ} {c : Cell} (hc : admissibleCell N c), slab N≤85 →
      ∀ j : ℕ, j<(certifiedAt (archiveIndex c hc.1)).layers.size →
        let z := archiveIndex c hc.1
        (volume (domain N (pairAt z) ∩ directionBad N (certifiedAt z).layers[j]! direction)).toReal ≤
          ((certifiedAt z).eps[j]!:ℝ)*probabilityWeight direction)
    {N : ℕ} {c : Cell} (hc : admissibleCell N c)
    (j : ℕ) (hj : j<(certifiedAt (archiveIndex c hc.1)).layers.size) :
    let z := archiveIndex c hc.1
    (volume (domain N (pairAt z) ∩ directionBad N (certifiedAt z).layers[j]! direction)).toReal ≤
      ((certifiedAt z).eps[j]!:ℝ)*probabilityWeight direction := by
  by_cases h : slab N≤85
  · exact hShort hc h j hj
  · let z := archiveIndex c hc.1
    have hL : (manuscriptTable[z.val]!).cell.L = slab N :=
      (congrArg Cell.L (archiveIndex_spec c hc.1).1).trans hc.2.1
    have hge : Nat.le 40 z.val := by
      have hz : ¬ z.val < 40 := fun hh => h (hL ▸ (short_archive_class z).mpr hh)
      exact Nat.le_of_not_lt hz
    exact high_actual_all z hge N
      (exactDelta (pairAt z).2 N/(N:ℝ))
      (GBLinnikOverlayFinalGateway.excluded N (pairAt z)) hL.symm j hj

end GBLinnikDir6
#print axioms GBLinnikDir6.actual_q6_of_short

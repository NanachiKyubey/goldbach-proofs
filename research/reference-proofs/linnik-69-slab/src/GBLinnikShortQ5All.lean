import GBLinnikShortQ5Bounds
import GBLinnikShortQ5Prefix00
import GBLinnikShortQ5Prefix01
import GBLinnikShortQ5Prefix10
import GBLinnikShortQ5Prefix11
import GBLinnikShortQ5Prefix20
import GBLinnikShortQ5Prefix21
import GBLinnikShortQ5Prefix30
import GBLinnikShortQ5Prefix31

open Set MeasureTheory
namespace GBLinnikShortQ5
open GBLinnikShortQ5Core GBLinnikShortQ5Weights GBLinnikSlabs GBLinnikPolygon.Batch
open GBLinnikGateFree GBLinnikActualGuardTransport GBLinnikDyadicPaddedCaps GBLinnikDyadicFinalCharge
open GBLinnikTable GBLinnikTableArithmetic GBLinnikTableInterface
open GBLinnikMajorAnalyticCompactRowsCharge GBLinnikRootPolygonBridge GBLinnikShortDirection

set_option maxRecDepth 10000 in
theorem numeric (L : ℕ) (lo : 71≤L) (hi : L≤85) (q : Fin 4) :
    fastMoment L (padBits L) (padCount L) (weight q) ≤ momentCap L q * scale * scale := by
  interval_cases L <;> fin_cases q
  · exact Prefix00.check (0:Fin 5)
  · exact Prefix10.check (0:Fin 5)
  · exact Prefix20.check (0:Fin 5)
  · exact Prefix30.check (0:Fin 5)
  · exact Prefix00.check (1:Fin 5)
  · exact Prefix10.check (1:Fin 5)
  · exact Prefix20.check (1:Fin 5)
  · exact Prefix30.check (1:Fin 5)
  · exact Prefix00.check (2:Fin 5)
  · exact Prefix10.check (2:Fin 5)
  · exact Prefix20.check (2:Fin 5)
  · exact Prefix30.check (2:Fin 5)
  · exact Prefix00.check (3:Fin 5)
  · exact Prefix10.check (3:Fin 5)
  · exact Prefix20.check (3:Fin 5)
  · exact Prefix30.check (3:Fin 5)
  · exact Prefix00.check (4:Fin 5)
  · exact Prefix10.check (4:Fin 5)
  · exact Prefix20.check (4:Fin 5)
  · exact Prefix30.check (4:Fin 5)
  · exact Prefix01.check (0:Fin 10)
  · exact Prefix11.check (0:Fin 10)
  · exact Prefix21.check (0:Fin 10)
  · exact Prefix31.check (0:Fin 10)
  · exact Prefix01.check (1:Fin 10)
  · exact Prefix11.check (1:Fin 10)
  · exact Prefix21.check (1:Fin 10)
  · exact Prefix31.check (1:Fin 10)
  · exact Prefix01.check (2:Fin 10)
  · exact Prefix11.check (2:Fin 10)
  · exact Prefix21.check (2:Fin 10)
  · exact Prefix31.check (2:Fin 10)
  · exact Prefix01.check (3:Fin 10)
  · exact Prefix11.check (3:Fin 10)
  · exact Prefix21.check (3:Fin 10)
  · exact Prefix31.check (3:Fin 10)
  · exact Prefix01.check (4:Fin 10)
  · exact Prefix11.check (4:Fin 10)
  · exact Prefix21.check (4:Fin 10)
  · exact Prefix31.check (4:Fin 10)
  · exact Prefix01.check (5:Fin 10)
  · exact Prefix11.check (5:Fin 10)
  · exact Prefix21.check (5:Fin 10)
  · exact Prefix31.check (5:Fin 10)
  · exact Prefix01.check (6:Fin 10)
  · exact Prefix11.check (6:Fin 10)
  · exact Prefix21.check (6:Fin 10)
  · exact Prefix31.check (6:Fin 10)
  · exact Prefix01.check (7:Fin 10)
  · exact Prefix11.check (7:Fin 10)
  · exact Prefix21.check (7:Fin 10)
  · exact Prefix31.check (7:Fin 10)
  · exact Prefix01.check (8:Fin 10)
  · exact Prefix11.check (8:Fin 10)
  · exact Prefix21.check (8:Fin 10)
  · exact Prefix31.check (8:Fin 10)
  · exact Prefix01.check (9:Fin 10)
  · exact Prefix11.check (9:Fin 10)
  · exact Prefix21.check (9:Fin 10)
  · exact Prefix31.check (9:Fin 10)

theorem actual_short {N : ℕ} {c : Cell} (hc : admissibleCell N c) (hL : slab N≤85)
    (j : ℕ) (hj : j<(certifiedAt (archiveIndex c hc.1)).layers.size) :
    let z := archiveIndex c hc.1
    (volume (domain N (pairAt z) ∩ directionBad N (certifiedAt z).layers[j]! 5)).toReal ≤
      ((certifiedAt z).eps[j]!:ℝ)*probabilityWeight 5 := actual_short_of_numeric numeric hc hL j hj


#print axioms actual_short
end GBLinnikShortQ5


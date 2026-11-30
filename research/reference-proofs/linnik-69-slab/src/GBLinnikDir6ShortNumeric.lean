import GBLinnikDir6ShortReal
import GBLinnikDir6ShortClassifier
import GBLinnikDir6ShortWeights
import GBLinnikDir6ShortQuickData
import GBLinnikDir6ShortF0P0Num71
import GBLinnikDir6ShortPureF1P0Sound
import GBLinnikDir6ShortPureF2P0Sound
import GBLinnikDir6ShortF0P0Num72
import GBLinnikDir6ShortF0P0Num73
import GBLinnikDir6ShortF0P0Num74
import GBLinnikDir6ShortF0P0Num75
import GBLinnikDir6ShortPureF0P1Sound
import GBLinnikDir6ShortPureF1P1Sound
import GBLinnikDir6ShortPureF2P1Sound
import GBLinnikDir6ShortPureF3P1Sound
open Set MeasureTheory
namespace GBLinnikDir6ShortCore
open GBLinnikSlabs GBLinnikPolygon.Batch GBLinnikShortDirection
open GBLinnikGateFree GBLinnikActualGuardTransport GBLinnikDyadicPaddedCaps GBLinnikDyadicFinalCharge
open GBLinnikTable GBLinnikTableArithmetic GBLinnikTableInterface GBLinnikTransfer
open GBLinnikMajorAnalyticCompactEndpointCaps GBLinnikMajorAnalyticCompactRowsCharge GBLinnikRootPolygonBridge
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def weight (q : Fin 4) : List ℕ := #[sw0,sw1,sw2,sw3][q.val]!

theorem weight_len (q : Fin 4) : (weight q).length=4096 := by
  fin_cases q
  · exact sw0_len
  · exact sw1_len
  · exact sw2_len
  · exact sw3_len

theorem weight_cap (q : Fin 4) : cap 11 a b (tiltOf q/3) (weight q) := by
  fin_cases q
  · exact sw0_cap
  · exact sw1_cap
  · exact sw2_cap
  · exact sw3_cap

theorem numeric (L : ℕ) (lo : 71≤L) (hi : L≤85) (q : Fin 4) :
    0<momentCap L q → fastMoment L (padBits L) (padCount L) (weight q) ≤ momentCap L q * scale * scale := by
  interval_cases L <;> fin_cases q
  · intro _; exact F0P0.fast71
  · intro _; exact F1P0Pure.fast71
  · intro _; exact F2P0Pure.fast71
  · intro h; exact False.elim ((show ¬ ((0:ℕ) < momentCap 71 (3:Fin 4)) by decide +kernel) h)
  · intro _; exact F0P0.fast72
  · intro _; exact F1P0Pure.fast72
  · intro _; exact F2P0Pure.fast72
  · intro h; exact False.elim ((show ¬ ((0:ℕ) < momentCap 72 (3:Fin 4)) by decide +kernel) h)
  · intro _; exact F0P0.fast73
  · intro _; exact F1P0Pure.fast73
  · intro _; exact F2P0Pure.fast73
  · intro h; exact False.elim ((show ¬ ((0:ℕ) < momentCap 73 (3:Fin 4)) by decide +kernel) h)
  · intro _; exact F0P0.fast74
  · intro _; exact F1P0Pure.fast74
  · intro _; exact F2P0Pure.fast74
  · intro h; exact False.elim ((show ¬ ((0:ℕ) < momentCap 74 (3:Fin 4)) by decide +kernel) h)
  · intro _; exact F0P0.fast75
  · intro _; exact F1P0Pure.fast75
  · intro _; exact F2P0Pure.fast75
  · intro h; exact False.elim ((show ¬ ((0:ℕ) < momentCap 75 (3:Fin 4)) by decide +kernel) h)
  · intro _; exact F0P1Pure.fast76
  · intro _; exact F1P1Pure.fast76
  · intro _; exact F2P1Pure.fast76
  · intro h; exact False.elim ((show ¬ ((0:ℕ) < momentCap 76 (3:Fin 4)) by decide +kernel) h)
  · intro _; exact F0P1Pure.fast77
  · intro _; exact F1P1Pure.fast77
  · intro _; exact F2P1Pure.fast77
  · intro h; exact False.elim ((show ¬ ((0:ℕ) < momentCap 77 (3:Fin 4)) by decide +kernel) h)
  · intro _; exact F0P1Pure.fast78
  · intro _; exact F1P1Pure.fast78
  · intro _; exact F2P1Pure.fast78
  · intro _; exact F3P1Pure.fast78
  · intro _; exact F0P1Pure.fast79
  · intro _; exact F1P1Pure.fast79
  · intro _; exact F2P1Pure.fast79
  · intro _; exact F3P1Pure.fast79
  · intro _; exact F0P1Pure.fast80
  · intro h; exact False.elim ((show ¬ ((0:ℕ) < momentCap 80 (1:Fin 4)) by decide +kernel) h)
  · intro _; exact F2P1Pure.fast80
  · intro _; exact F3P1Pure.fast80
  · intro _; exact F0P1Pure.fast81
  · intro h; exact False.elim ((show ¬ ((0:ℕ) < momentCap 81 (1:Fin 4)) by decide +kernel) h)
  · intro _; exact F2P1Pure.fast81
  · intro _; exact F3P1Pure.fast81
  · intro _; exact F0P1Pure.fast82
  · intro h; exact False.elim ((show ¬ ((0:ℕ) < momentCap 82 (1:Fin 4)) by decide +kernel) h)
  · intro _; exact F2P1Pure.fast82
  · intro _; exact F3P1Pure.fast82
  · intro _; exact F0P1Pure.fast83
  · intro h; exact False.elim ((show ¬ ((0:ℕ) < momentCap 83 (1:Fin 4)) by decide +kernel) h)
  · intro _; exact F2P1Pure.fast83
  · intro _; exact F3P1Pure.fast83
  · intro _; exact F0P1Pure.fast84
  · intro h; exact False.elim ((show ¬ ((0:ℕ) < momentCap 84 (1:Fin 4)) by decide +kernel) h)
  · intro _; exact F2P1Pure.fast84
  · intro _; exact F3P1Pure.fast84
  · intro _; exact F0P1Pure.fast85
  · intro h; exact False.elim ((show ¬ ((0:ℕ) < momentCap 85 (1:Fin 4)) by decide +kernel) h)
  · intro _; exact F2P1Pure.fast85
  · intro _; exact F3P1Pure.fast85

end GBLinnikDir6ShortCore

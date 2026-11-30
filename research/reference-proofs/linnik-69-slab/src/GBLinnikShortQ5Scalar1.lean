import GBLinnikShortQ5ScalarsData
import GBLinnikShortQ5ScalarInt
import GBLinnikPolygonCasesAll

namespace GBLinnikShortQ5Core
open GBLinnikPolygon.Batch
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar71_4 : ∀ j : Fin 24, ScalarOK certified71_4 71 j.val
    (pick71_4[j.val]!) (momentCap 71 (pick71_4[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ j : Fin 24, IntOK certified71_4 71 j.val
    (pick71_4[j.val]!) (momentCap 71 (pick71_4[j.val]!))) j

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar71_5 : ∀ j : Fin 24, ScalarOK certified71_5 71 j.val
    (pick71_5[j.val]!) (momentCap 71 (pick71_5[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ j : Fin 24, IntOK certified71_5 71 j.val
    (pick71_5[j.val]!) (momentCap 71 (pick71_5[j.val]!))) j

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar72_0 : ∀ j : Fin 24, ScalarOK certified72_0 72 j.val
    (pick72_0[j.val]!) (momentCap 72 (pick72_0[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ j : Fin 24, IntOK certified72_0 72 j.val
    (pick72_0[j.val]!) (momentCap 72 (pick72_0[j.val]!))) j

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar72_1 : ∀ j : Fin 24, ScalarOK certified72_1 72 j.val
    (pick72_1[j.val]!) (momentCap 72 (pick72_1[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ j : Fin 24, IntOK certified72_1 72 j.val
    (pick72_1[j.val]!) (momentCap 72 (pick72_1[j.val]!))) j
end GBLinnikShortQ5Core


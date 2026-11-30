import GBLinnikShortQ5ScalarsData
import GBLinnikShortQ5ScalarInt
import GBLinnikPolygonCasesAll

namespace GBLinnikShortQ5Core
open GBLinnikPolygon.Batch
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar71_0 : ∀ j : Fin 24, ScalarOK certified71_0 71 j.val
    (pick71_0[j.val]!) (momentCap 71 (pick71_0[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ j : Fin 24, IntOK certified71_0 71 j.val
    (pick71_0[j.val]!) (momentCap 71 (pick71_0[j.val]!))) j

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar71_1 : ∀ j : Fin 24, ScalarOK certified71_1 71 j.val
    (pick71_1[j.val]!) (momentCap 71 (pick71_1[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ j : Fin 24, IntOK certified71_1 71 j.val
    (pick71_1[j.val]!) (momentCap 71 (pick71_1[j.val]!))) j

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar71_2 : ∀ j : Fin 24, ScalarOK certified71_2 71 j.val
    (pick71_2[j.val]!) (momentCap 71 (pick71_2[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ j : Fin 24, IntOK certified71_2 71 j.val
    (pick71_2[j.val]!) (momentCap 71 (pick71_2[j.val]!))) j

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar71_3 : ∀ j : Fin 24, ScalarOK certified71_3 71 j.val
    (pick71_3[j.val]!) (momentCap 71 (pick71_3[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ j : Fin 24, IntOK certified71_3 71 j.val
    (pick71_3[j.val]!) (momentCap 71 (pick71_3[j.val]!))) j
end GBLinnikShortQ5Core


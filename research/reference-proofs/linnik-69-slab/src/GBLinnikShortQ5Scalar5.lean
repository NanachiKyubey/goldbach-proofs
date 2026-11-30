import GBLinnikShortQ5ScalarsData
import GBLinnikShortQ5ScalarInt
import GBLinnikPolygonCasesAll

namespace GBLinnikShortQ5Core
open GBLinnikPolygon.Batch
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar76_0 : ∀ j : Fin 24, ScalarOK certified76_0 76 j.val
    (pick76_0[j.val]!) (momentCap 76 (pick76_0[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ j : Fin 24, IntOK certified76_0 76 j.val
    (pick76_0[j.val]!) (momentCap 76 (pick76_0[j.val]!))) j

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar76_1 : ∀ j : Fin 24, ScalarOK certified76_1 76 j.val
    (pick76_1[j.val]!) (momentCap 76 (pick76_1[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ j : Fin 24, IntOK certified76_1 76 j.val
    (pick76_1[j.val]!) (momentCap 76 (pick76_1[j.val]!))) j

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar77_0 : ∀ j : Fin 24, ScalarOK certified77_0 77 j.val
    (pick77_0[j.val]!) (momentCap 77 (pick77_0[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ j : Fin 24, IntOK certified77_0 77 j.val
    (pick77_0[j.val]!) (momentCap 77 (pick77_0[j.val]!))) j

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar77_1 : ∀ j : Fin 24, ScalarOK certified77_1 77 j.val
    (pick77_1[j.val]!) (momentCap 77 (pick77_1[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ j : Fin 24, IntOK certified77_1 77 j.val
    (pick77_1[j.val]!) (momentCap 77 (pick77_1[j.val]!))) j
end GBLinnikShortQ5Core


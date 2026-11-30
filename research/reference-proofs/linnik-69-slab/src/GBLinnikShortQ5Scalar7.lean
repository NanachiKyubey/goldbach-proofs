import GBLinnikShortQ5ScalarsData
import GBLinnikShortQ5ScalarInt
import GBLinnikPolygonCasesAll

namespace GBLinnikShortQ5Core
open GBLinnikPolygon.Batch
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar80_0 : ∀ j : Fin 24, ScalarOK certified80_0 80 j.val
    (pick80_0[j.val]!) (momentCap 80 (pick80_0[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ j : Fin 24, IntOK certified80_0 80 j.val
    (pick80_0[j.val]!) (momentCap 80 (pick80_0[j.val]!))) j

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar80_1 : ∀ j : Fin 24, ScalarOK certified80_1 80 j.val
    (pick80_1[j.val]!) (momentCap 80 (pick80_1[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ j : Fin 24, IntOK certified80_1 80 j.val
    (pick80_1[j.val]!) (momentCap 80 (pick80_1[j.val]!))) j

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar81_0 : ∀ j : Fin 24, ScalarOK certified81_0 81 j.val
    (pick81_0[j.val]!) (momentCap 81 (pick81_0[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ j : Fin 24, IntOK certified81_0 81 j.val
    (pick81_0[j.val]!) (momentCap 81 (pick81_0[j.val]!))) j

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar81_1 : ∀ j : Fin 24, ScalarOK certified81_1 81 j.val
    (pick81_1[j.val]!) (momentCap 81 (pick81_1[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ j : Fin 24, IntOK certified81_1 81 j.val
    (pick81_1[j.val]!) (momentCap 81 (pick81_1[j.val]!))) j
end GBLinnikShortQ5Core


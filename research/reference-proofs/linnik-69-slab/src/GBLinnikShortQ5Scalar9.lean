import GBLinnikShortQ5ScalarsData
import GBLinnikShortQ5ScalarInt
import GBLinnikPolygonCasesAll

namespace GBLinnikShortQ5Core
open GBLinnikPolygon.Batch
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar84_0 : ∀ j : Fin 24, ScalarOK certified84_0 84 j.val
    (pick84_0[j.val]!) (momentCap 84 (pick84_0[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ j : Fin 24, IntOK certified84_0 84 j.val
    (pick84_0[j.val]!) (momentCap 84 (pick84_0[j.val]!))) j

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar84_1 : ∀ j : Fin 24, ScalarOK certified84_1 84 j.val
    (pick84_1[j.val]!) (momentCap 84 (pick84_1[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ j : Fin 24, IntOK certified84_1 84 j.val
    (pick84_1[j.val]!) (momentCap 84 (pick84_1[j.val]!))) j

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar85_0 : ∀ j : Fin 24, ScalarOK certified85_0 85 j.val
    (pick85_0[j.val]!) (momentCap 85 (pick85_0[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ j : Fin 24, IntOK certified85_0 85 j.val
    (pick85_0[j.val]!) (momentCap 85 (pick85_0[j.val]!))) j

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar85_1 : ∀ j : Fin 24, ScalarOK certified85_1 85 j.val
    (pick85_1[j.val]!) (momentCap 85 (pick85_1[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ j : Fin 24, IntOK certified85_1 85 j.val
    (pick85_1[j.val]!) (momentCap 85 (pick85_1[j.val]!))) j
end GBLinnikShortQ5Core


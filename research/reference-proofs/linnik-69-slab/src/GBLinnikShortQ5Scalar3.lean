import GBLinnikShortQ5ScalarsData
import GBLinnikShortQ5ScalarInt
import GBLinnikPolygonCasesAll

namespace GBLinnikShortQ5Core
open GBLinnikPolygon.Batch
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar73_2 : ∀ j : Fin 24, ScalarOK certified73_2 73 j.val
    (pick73_2[j.val]!) (momentCap 73 (pick73_2[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ j : Fin 24, IntOK certified73_2 73 j.val
    (pick73_2[j.val]!) (momentCap 73 (pick73_2[j.val]!))) j

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar73_3 : ∀ j : Fin 24, ScalarOK certified73_3 73 j.val
    (pick73_3[j.val]!) (momentCap 73 (pick73_3[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ j : Fin 24, IntOK certified73_3 73 j.val
    (pick73_3[j.val]!) (momentCap 73 (pick73_3[j.val]!))) j

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar74_0 : ∀ j : Fin 24, ScalarOK certified74_0 74 j.val
    (pick74_0[j.val]!) (momentCap 74 (pick74_0[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ j : Fin 24, IntOK certified74_0 74 j.val
    (pick74_0[j.val]!) (momentCap 74 (pick74_0[j.val]!))) j

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar74_1 : ∀ j : Fin 24, ScalarOK certified74_1 74 j.val
    (pick74_1[j.val]!) (momentCap 74 (pick74_1[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ j : Fin 24, IntOK certified74_1 74 j.val
    (pick74_1[j.val]!) (momentCap 74 (pick74_1[j.val]!))) j
end GBLinnikShortQ5Core


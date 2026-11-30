import GBLinnikShortQ5ScalarsData
import GBLinnikShortQ5ScalarInt
import GBLinnikPolygonCasesAll

namespace GBLinnikShortQ5Core
open GBLinnikPolygon.Batch
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar74_2 : ∀ j : Fin 24, ScalarOK certified74_2 74 j.val
    (pick74_2[j.val]!) (momentCap 74 (pick74_2[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ j : Fin 24, IntOK certified74_2 74 j.val
    (pick74_2[j.val]!) (momentCap 74 (pick74_2[j.val]!))) j

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar74_3 : ∀ j : Fin 24, ScalarOK certified74_3 74 j.val
    (pick74_3[j.val]!) (momentCap 74 (pick74_3[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ j : Fin 24, IntOK certified74_3 74 j.val
    (pick74_3[j.val]!) (momentCap 74 (pick74_3[j.val]!))) j

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar75_0 : ∀ j : Fin 24, ScalarOK certified75_0 75 j.val
    (pick75_0[j.val]!) (momentCap 75 (pick75_0[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ j : Fin 24, IntOK certified75_0 75 j.val
    (pick75_0[j.val]!) (momentCap 75 (pick75_0[j.val]!))) j

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar75_1 : ∀ j : Fin 24, ScalarOK certified75_1 75 j.val
    (pick75_1[j.val]!) (momentCap 75 (pick75_1[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ j : Fin 24, IntOK certified75_1 75 j.val
    (pick75_1[j.val]!) (momentCap 75 (pick75_1[j.val]!))) j
end GBLinnikShortQ5Core


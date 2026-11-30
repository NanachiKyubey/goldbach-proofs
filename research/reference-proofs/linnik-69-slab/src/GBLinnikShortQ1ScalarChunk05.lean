import GBLinnikShortQ1ScalarData
import GBLinnikShortQ1ScalarInt
namespace GBLinnikShortQ1Core
open GBLinnikPolygon.Batch
def pick76_0 : Array (Fin 4) := #[0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,2,2]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar76_0 : ∀ j : Fin 24, ScalarOK certified76_0 76 j.val
    (pick76_0[j.val]!) (momentCap 76 (pick76_0[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ k : Fin 24, IntOK certified76_0 76 k.val
    (pick76_0[k.val]!) (momentCap 76 (pick76_0[k.val]!))) j
def pick76_1 : Array (Fin 4) := #[0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,2,2]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar76_1 : ∀ j : Fin 24, ScalarOK certified76_1 76 j.val
    (pick76_1[j.val]!) (momentCap 76 (pick76_1[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ k : Fin 24, IntOK certified76_1 76 k.val
    (pick76_1[k.val]!) (momentCap 76 (pick76_1[k.val]!))) j
def pick77_0 : Array (Fin 4) := #[0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,2]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar77_0 : ∀ j : Fin 24, ScalarOK certified77_0 77 j.val
    (pick77_0[j.val]!) (momentCap 77 (pick77_0[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ k : Fin 24, IntOK certified77_0 77 k.val
    (pick77_0[k.val]!) (momentCap 77 (pick77_0[k.val]!))) j
def pick77_1 : Array (Fin 4) := #[0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,2]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar77_1 : ∀ j : Fin 24, ScalarOK certified77_1 77 j.val
    (pick77_1[j.val]!) (momentCap 77 (pick77_1[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ k : Fin 24, IntOK certified77_1 77 k.val
    (pick77_1[k.val]!) (momentCap 77 (pick77_1[k.val]!))) j
end GBLinnikShortQ1Core

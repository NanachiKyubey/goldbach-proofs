import GBLinnikShortQ1ScalarData
import GBLinnikShortQ1ScalarInt
namespace GBLinnikShortQ1Core
open GBLinnikPolygon.Batch
def pick78_0 : Array (Fin 4) := #[0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar78_0 : ∀ j : Fin 24, ScalarOK certified78_0 78 j.val
    (pick78_0[j.val]!) (momentCap 78 (pick78_0[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ k : Fin 24, IntOK certified78_0 78 k.val
    (pick78_0[k.val]!) (momentCap 78 (pick78_0[k.val]!))) j
def pick78_1 : Array (Fin 4) := #[0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,2]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar78_1 : ∀ j : Fin 24, ScalarOK certified78_1 78 j.val
    (pick78_1[j.val]!) (momentCap 78 (pick78_1[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ k : Fin 24, IntOK certified78_1 78 k.val
    (pick78_1[k.val]!) (momentCap 78 (pick78_1[k.val]!))) j
def pick79_0 : Array (Fin 4) := #[0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar79_0 : ∀ j : Fin 24, ScalarOK certified79_0 79 j.val
    (pick79_0[j.val]!) (momentCap 79 (pick79_0[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ k : Fin 24, IntOK certified79_0 79 k.val
    (pick79_0[k.val]!) (momentCap 79 (pick79_0[k.val]!))) j
def pick79_1 : Array (Fin 4) := #[0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar79_1 : ∀ j : Fin 24, ScalarOK certified79_1 79 j.val
    (pick79_1[j.val]!) (momentCap 79 (pick79_1[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ k : Fin 24, IntOK certified79_1 79 k.val
    (pick79_1[k.val]!) (momentCap 79 (pick79_1[k.val]!))) j
end GBLinnikShortQ1Core

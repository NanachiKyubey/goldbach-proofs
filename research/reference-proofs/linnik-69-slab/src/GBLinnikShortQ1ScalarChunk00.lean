import GBLinnikShortQ1ScalarData
import GBLinnikShortQ1ScalarInt
namespace GBLinnikShortQ1Core
open GBLinnikPolygon.Batch
def pick71_0 : Array (Fin 4) := #[0,0,0,0,1,1,1,1,1,1,1,1,2,2,2,2,2,3,3,3,3,3,3,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar71_0 : ∀ j : Fin 24, ScalarOK certified71_0 71 j.val
    (pick71_0[j.val]!) (momentCap 71 (pick71_0[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ k : Fin 24, IntOK certified71_0 71 k.val
    (pick71_0[k.val]!) (momentCap 71 (pick71_0[k.val]!))) j
def pick71_1 : Array (Fin 4) := #[0,0,0,0,1,1,1,1,1,1,1,2,2,2,2,2,2,3,3,3,3,3,3,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar71_1 : ∀ j : Fin 24, ScalarOK certified71_1 71 j.val
    (pick71_1[j.val]!) (momentCap 71 (pick71_1[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ k : Fin 24, IntOK certified71_1 71 k.val
    (pick71_1[k.val]!) (momentCap 71 (pick71_1[k.val]!))) j
def pick71_2 : Array (Fin 4) := #[0,0,0,0,1,1,1,1,1,1,1,2,2,2,2,2,2,3,3,3,3,3,3,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar71_2 : ∀ j : Fin 24, ScalarOK certified71_2 71 j.val
    (pick71_2[j.val]!) (momentCap 71 (pick71_2[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ k : Fin 24, IntOK certified71_2 71 k.val
    (pick71_2[k.val]!) (momentCap 71 (pick71_2[k.val]!))) j
def pick71_3 : Array (Fin 4) := #[0,0,0,1,1,1,1,1,1,1,1,2,2,2,2,2,2,3,3,3,3,3,3,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar71_3 : ∀ j : Fin 24, ScalarOK certified71_3 71 j.val
    (pick71_3[j.val]!) (momentCap 71 (pick71_3[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ k : Fin 24, IntOK certified71_3 71 k.val
    (pick71_3[k.val]!) (momentCap 71 (pick71_3[k.val]!))) j
end GBLinnikShortQ1Core

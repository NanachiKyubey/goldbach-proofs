import GBLinnikShortQ1ScalarData
import GBLinnikShortQ1ScalarInt
namespace GBLinnikShortQ1Core
open GBLinnikPolygon.Batch
def pick71_4 : Array (Fin 4) := #[0,0,0,1,1,1,1,1,1,1,1,2,2,2,2,2,2,3,3,3,3,3,3,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar71_4 : ∀ j : Fin 24, ScalarOK certified71_4 71 j.val
    (pick71_4[j.val]!) (momentCap 71 (pick71_4[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ k : Fin 24, IntOK certified71_4 71 k.val
    (pick71_4[k.val]!) (momentCap 71 (pick71_4[k.val]!))) j
def pick71_5 : Array (Fin 4) := #[0,0,0,1,1,1,1,1,1,1,1,2,2,2,2,2,2,3,3,3,3,3,3,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar71_5 : ∀ j : Fin 24, ScalarOK certified71_5 71 j.val
    (pick71_5[j.val]!) (momentCap 71 (pick71_5[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ k : Fin 24, IntOK certified71_5 71 k.val
    (pick71_5[k.val]!) (momentCap 71 (pick71_5[k.val]!))) j
def pick72_0 : Array (Fin 4) := #[0,0,0,0,0,1,1,1,1,1,1,1,2,2,2,2,2,2,3,3,3,3,3,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar72_0 : ∀ j : Fin 24, ScalarOK certified72_0 72 j.val
    (pick72_0[j.val]!) (momentCap 72 (pick72_0[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ k : Fin 24, IntOK certified72_0 72 k.val
    (pick72_0[k.val]!) (momentCap 72 (pick72_0[k.val]!))) j
def pick72_1 : Array (Fin 4) := #[0,0,0,0,1,1,1,1,1,1,1,1,2,2,2,2,2,2,3,3,3,3,3,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar72_1 : ∀ j : Fin 24, ScalarOK certified72_1 72 j.val
    (pick72_1[j.val]!) (momentCap 72 (pick72_1[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ k : Fin 24, IntOK certified72_1 72 k.val
    (pick72_1[k.val]!) (momentCap 72 (pick72_1[k.val]!))) j
end GBLinnikShortQ1Core

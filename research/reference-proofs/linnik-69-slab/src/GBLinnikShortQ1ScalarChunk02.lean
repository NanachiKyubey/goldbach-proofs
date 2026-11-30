import GBLinnikShortQ1ScalarData
import GBLinnikShortQ1ScalarInt
namespace GBLinnikShortQ1Core
open GBLinnikPolygon.Batch
def pick72_2 : Array (Fin 4) := #[0,0,0,0,1,1,1,1,1,1,1,1,2,2,2,2,2,2,3,3,3,3,3,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar72_2 : ∀ j : Fin 24, ScalarOK certified72_2 72 j.val
    (pick72_2[j.val]!) (momentCap 72 (pick72_2[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ k : Fin 24, IntOK certified72_2 72 k.val
    (pick72_2[k.val]!) (momentCap 72 (pick72_2[k.val]!))) j
def pick72_3 : Array (Fin 4) := #[0,0,0,0,1,1,1,1,1,1,1,2,2,2,2,2,2,3,3,3,3,3,3,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar72_3 : ∀ j : Fin 24, ScalarOK certified72_3 72 j.val
    (pick72_3[j.val]!) (momentCap 72 (pick72_3[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ k : Fin 24, IntOK certified72_3 72 k.val
    (pick72_3[k.val]!) (momentCap 72 (pick72_3[k.val]!))) j
def pick73_0 : Array (Fin 4) := #[0,0,0,0,0,1,1,1,1,1,1,1,1,2,2,2,2,2,2,3,3,3,3,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar73_0 : ∀ j : Fin 24, ScalarOK certified73_0 73 j.val
    (pick73_0[j.val]!) (momentCap 73 (pick73_0[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ k : Fin 24, IntOK certified73_0 73 k.val
    (pick73_0[k.val]!) (momentCap 73 (pick73_0[k.val]!))) j
def pick73_1 : Array (Fin 4) := #[0,0,0,0,0,1,1,1,1,1,1,1,1,2,2,2,2,2,2,3,3,3,3,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar73_1 : ∀ j : Fin 24, ScalarOK certified73_1 73 j.val
    (pick73_1[j.val]!) (momentCap 73 (pick73_1[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ k : Fin 24, IntOK certified73_1 73 k.val
    (pick73_1[k.val]!) (momentCap 73 (pick73_1[k.val]!))) j
end GBLinnikShortQ1Core

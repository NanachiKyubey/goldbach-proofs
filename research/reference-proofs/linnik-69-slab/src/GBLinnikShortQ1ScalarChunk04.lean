import GBLinnikShortQ1ScalarData
import GBLinnikShortQ1ScalarInt
namespace GBLinnikShortQ1Core
open GBLinnikPolygon.Batch
def pick74_2 : Array (Fin 4) := #[0,0,0,0,0,1,1,1,1,1,1,1,1,2,2,2,2,2,2,3,3,3,3,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar74_2 : ∀ j : Fin 24, ScalarOK certified74_2 74 j.val
    (pick74_2[j.val]!) (momentCap 74 (pick74_2[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ k : Fin 24, IntOK certified74_2 74 k.val
    (pick74_2[k.val]!) (momentCap 74 (pick74_2[k.val]!))) j
def pick74_3 : Array (Fin 4) := #[0,0,0,0,0,1,1,1,1,1,1,1,1,2,2,2,2,2,2,3,3,3,3,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar74_3 : ∀ j : Fin 24, ScalarOK certified74_3 74 j.val
    (pick74_3[j.val]!) (momentCap 74 (pick74_3[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ k : Fin 24, IntOK certified74_3 74 k.val
    (pick74_3[k.val]!) (momentCap 74 (pick74_3[k.val]!))) j
def pick75_0 : Array (Fin 4) := #[0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,3,3,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar75_0 : ∀ j : Fin 24, ScalarOK certified75_0 75 j.val
    (pick75_0[j.val]!) (momentCap 75 (pick75_0[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ k : Fin 24, IntOK certified75_0 75 k.val
    (pick75_0[k.val]!) (momentCap 75 (pick75_0[k.val]!))) j
def pick75_1 : Array (Fin 4) := #[0,0,0,0,0,0,1,1,1,1,1,1,1,1,2,2,2,2,2,2,3,3,3,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar75_1 : ∀ j : Fin 24, ScalarOK certified75_1 75 j.val
    (pick75_1[j.val]!) (momentCap 75 (pick75_1[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ k : Fin 24, IntOK certified75_1 75 k.val
    (pick75_1[k.val]!) (momentCap 75 (pick75_1[k.val]!))) j
end GBLinnikShortQ1Core

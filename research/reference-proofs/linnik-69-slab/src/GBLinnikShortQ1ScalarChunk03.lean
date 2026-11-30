import GBLinnikShortQ1ScalarData
import GBLinnikShortQ1ScalarInt
namespace GBLinnikShortQ1Core
open GBLinnikPolygon.Batch
def pick73_2 : Array (Fin 4) := #[0,0,0,0,0,1,1,1,1,1,1,1,1,2,2,2,2,2,2,3,3,3,3,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar73_2 : ∀ j : Fin 24, ScalarOK certified73_2 73 j.val
    (pick73_2[j.val]!) (momentCap 73 (pick73_2[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ k : Fin 24, IntOK certified73_2 73 k.val
    (pick73_2[k.val]!) (momentCap 73 (pick73_2[k.val]!))) j
def pick73_3 : Array (Fin 4) := #[0,0,0,0,1,1,1,1,1,1,1,1,2,2,2,2,2,2,3,3,3,3,3,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar73_3 : ∀ j : Fin 24, ScalarOK certified73_3 73 j.val
    (pick73_3[j.val]!) (momentCap 73 (pick73_3[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ k : Fin 24, IntOK certified73_3 73 k.val
    (pick73_3[k.val]!) (momentCap 73 (pick73_3[k.val]!))) j
def pick74_0 : Array (Fin 4) := #[0,0,0,0,0,0,1,1,1,1,1,1,1,1,2,2,2,2,2,2,3,3,3,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar74_0 : ∀ j : Fin 24, ScalarOK certified74_0 74 j.val
    (pick74_0[j.val]!) (momentCap 74 (pick74_0[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ k : Fin 24, IntOK certified74_0 74 k.val
    (pick74_0[k.val]!) (momentCap 74 (pick74_0[k.val]!))) j
def pick74_1 : Array (Fin 4) := #[0,0,0,0,0,0,1,1,1,1,1,1,1,1,2,2,2,2,2,2,3,3,3,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar74_1 : ∀ j : Fin 24, ScalarOK certified74_1 74 j.val
    (pick74_1[j.val]!) (momentCap 74 (pick74_1[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ k : Fin 24, IntOK certified74_1 74 k.val
    (pick74_1[k.val]!) (momentCap 74 (pick74_1[k.val]!))) j
end GBLinnikShortQ1Core

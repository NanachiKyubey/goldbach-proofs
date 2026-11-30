import GBLinnikShortQ1ScalarData
import GBLinnikShortQ1ScalarInt
namespace GBLinnikShortQ1Core
open GBLinnikPolygon.Batch
def pick82_0 : Array (Fin 4) := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar82_0 : ∀ j : Fin 24, ScalarOK certified82_0 82 j.val
    (pick82_0[j.val]!) (momentCap 82 (pick82_0[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ k : Fin 24, IntOK certified82_0 82 k.val
    (pick82_0[k.val]!) (momentCap 82 (pick82_0[k.val]!))) j
def pick82_1 : Array (Fin 4) := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar82_1 : ∀ j : Fin 24, ScalarOK certified82_1 82 j.val
    (pick82_1[j.val]!) (momentCap 82 (pick82_1[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ k : Fin 24, IntOK certified82_1 82 k.val
    (pick82_1[k.val]!) (momentCap 82 (pick82_1[k.val]!))) j
def pick83_0 : Array (Fin 4) := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar83_0 : ∀ j : Fin 24, ScalarOK certified83_0 83 j.val
    (pick83_0[j.val]!) (momentCap 83 (pick83_0[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ k : Fin 24, IntOK certified83_0 83 k.val
    (pick83_0[k.val]!) (momentCap 83 (pick83_0[k.val]!))) j
def pick83_1 : Array (Fin 4) := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar83_1 : ∀ j : Fin 24, ScalarOK certified83_1 83 j.val
    (pick83_1[j.val]!) (momentCap 83 (pick83_1[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ k : Fin 24, IntOK certified83_1 83 k.val
    (pick83_1[k.val]!) (momentCap 83 (pick83_1[k.val]!))) j
end GBLinnikShortQ1Core

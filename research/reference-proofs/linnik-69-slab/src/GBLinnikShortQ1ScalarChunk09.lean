import GBLinnikShortQ1ScalarData
import GBLinnikShortQ1ScalarInt
namespace GBLinnikShortQ1Core
open GBLinnikPolygon.Batch
def pick84_0 : Array (Fin 4) := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar84_0 : ∀ j : Fin 24, ScalarOK certified84_0 84 j.val
    (pick84_0[j.val]!) (momentCap 84 (pick84_0[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ k : Fin 24, IntOK certified84_0 84 k.val
    (pick84_0[k.val]!) (momentCap 84 (pick84_0[k.val]!))) j
def pick84_1 : Array (Fin 4) := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar84_1 : ∀ j : Fin 24, ScalarOK certified84_1 84 j.val
    (pick84_1[j.val]!) (momentCap 84 (pick84_1[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ k : Fin 24, IntOK certified84_1 84 k.val
    (pick84_1[k.val]!) (momentCap 84 (pick84_1[k.val]!))) j
def pick85_0 : Array (Fin 4) := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar85_0 : ∀ j : Fin 24, ScalarOK certified85_0 85 j.val
    (pick85_0[j.val]!) (momentCap 85 (pick85_0[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ k : Fin 24, IntOK certified85_0 85 k.val
    (pick85_0[k.val]!) (momentCap 85 (pick85_0[k.val]!))) j
def pick85_1 : Array (Fin 4) := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar85_1 : ∀ j : Fin 24, ScalarOK certified85_1 85 j.val
    (pick85_1[j.val]!) (momentCap 85 (pick85_1[j.val]!)) := by
  intro j
  apply intOK_sound
  exact (by decide +kernel : ∀ k : Fin 24, IntOK certified85_1 85 k.val
    (pick85_1[k.val]!) (momentCap 85 (pick85_1[k.val]!))) j
end GBLinnikShortQ1Core

import GBLinnikShortQ4ScalarsData
import GBLinnikShortQ4ScalarInt
namespace GBLinnikShortQ4Core
open GBLinnikPolygon.Batch
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem scalar82_0 (j : Fin 24) : ScalarOK certified82_0 82 j.val (pick82_0[j.val]!) (momentCap 82 (pick82_0[j.val]!)) := by
  have h : ∀ k : Fin 24, IntOK certified82_0 82 k.val (pick82_0[k.val]!) (momentCap 82 (pick82_0[k.val]!)) := by decide +kernel
  exact intOK_sound (h j)
theorem scalar82_1 (j : Fin 24) : ScalarOK certified82_1 82 j.val (pick82_1[j.val]!) (momentCap 82 (pick82_1[j.val]!)) := by
  have h : ∀ k : Fin 24, IntOK certified82_1 82 k.val (pick82_1[k.val]!) (momentCap 82 (pick82_1[k.val]!)) := by decide +kernel
  exact intOK_sound (h j)
theorem scalar83_0 (j : Fin 24) : ScalarOK certified83_0 83 j.val (pick83_0[j.val]!) (momentCap 83 (pick83_0[j.val]!)) := by
  have h : ∀ k : Fin 24, IntOK certified83_0 83 k.val (pick83_0[k.val]!) (momentCap 83 (pick83_0[k.val]!)) := by decide +kernel
  exact intOK_sound (h j)
theorem scalar83_1 (j : Fin 24) : ScalarOK certified83_1 83 j.val (pick83_1[j.val]!) (momentCap 83 (pick83_1[j.val]!)) := by
  have h : ∀ k : Fin 24, IntOK certified83_1 83 k.val (pick83_1[k.val]!) (momentCap 83 (pick83_1[k.val]!)) := by decide +kernel
  exact intOK_sound (h j)
end GBLinnikShortQ4Core

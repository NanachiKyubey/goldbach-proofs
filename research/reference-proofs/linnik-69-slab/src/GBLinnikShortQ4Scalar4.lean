import GBLinnikShortQ4ScalarsData
import GBLinnikShortQ4ScalarInt
namespace GBLinnikShortQ4Core
open GBLinnikPolygon.Batch
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem scalar74_2 (j : Fin 24) : ScalarOK certified74_2 74 j.val (pick74_2[j.val]!) (momentCap 74 (pick74_2[j.val]!)) := by
  have h : ∀ k : Fin 24, IntOK certified74_2 74 k.val (pick74_2[k.val]!) (momentCap 74 (pick74_2[k.val]!)) := by decide +kernel
  exact intOK_sound (h j)
theorem scalar74_3 (j : Fin 24) : ScalarOK certified74_3 74 j.val (pick74_3[j.val]!) (momentCap 74 (pick74_3[j.val]!)) := by
  have h : ∀ k : Fin 24, IntOK certified74_3 74 k.val (pick74_3[k.val]!) (momentCap 74 (pick74_3[k.val]!)) := by decide +kernel
  exact intOK_sound (h j)
theorem scalar75_0 (j : Fin 24) : ScalarOK certified75_0 75 j.val (pick75_0[j.val]!) (momentCap 75 (pick75_0[j.val]!)) := by
  have h : ∀ k : Fin 24, IntOK certified75_0 75 k.val (pick75_0[k.val]!) (momentCap 75 (pick75_0[k.val]!)) := by decide +kernel
  exact intOK_sound (h j)
theorem scalar75_1 (j : Fin 24) : ScalarOK certified75_1 75 j.val (pick75_1[j.val]!) (momentCap 75 (pick75_1[j.val]!)) := by
  have h : ∀ k : Fin 24, IntOK certified75_1 75 k.val (pick75_1[k.val]!) (momentCap 75 (pick75_1[k.val]!)) := by decide +kernel
  exact intOK_sound (h j)
end GBLinnikShortQ4Core

import GBLinnikShortQ4ScalarsData
import GBLinnikShortQ4ScalarInt
namespace GBLinnikShortQ4Core
open GBLinnikPolygon.Batch
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem scalar73_2 (j : Fin 24) : ScalarOK certified73_2 73 j.val (pick73_2[j.val]!) (momentCap 73 (pick73_2[j.val]!)) := by
  have h : ∀ k : Fin 24, IntOK certified73_2 73 k.val (pick73_2[k.val]!) (momentCap 73 (pick73_2[k.val]!)) := by decide +kernel
  exact intOK_sound (h j)
theorem scalar73_3 (j : Fin 24) : ScalarOK certified73_3 73 j.val (pick73_3[j.val]!) (momentCap 73 (pick73_3[j.val]!)) := by
  have h : ∀ k : Fin 24, IntOK certified73_3 73 k.val (pick73_3[k.val]!) (momentCap 73 (pick73_3[k.val]!)) := by decide +kernel
  exact intOK_sound (h j)
theorem scalar74_0 (j : Fin 24) : ScalarOK certified74_0 74 j.val (pick74_0[j.val]!) (momentCap 74 (pick74_0[j.val]!)) := by
  have h : ∀ k : Fin 24, IntOK certified74_0 74 k.val (pick74_0[k.val]!) (momentCap 74 (pick74_0[k.val]!)) := by decide +kernel
  exact intOK_sound (h j)
theorem scalar74_1 (j : Fin 24) : ScalarOK certified74_1 74 j.val (pick74_1[j.val]!) (momentCap 74 (pick74_1[j.val]!)) := by
  have h : ∀ k : Fin 24, IntOK certified74_1 74 k.val (pick74_1[k.val]!) (momentCap 74 (pick74_1[k.val]!)) := by decide +kernel
  exact intOK_sound (h j)
end GBLinnikShortQ4Core

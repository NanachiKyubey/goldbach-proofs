import GBLinnikShortQ4ScalarsData
import GBLinnikShortQ4ScalarInt
namespace GBLinnikShortQ4Core
open GBLinnikPolygon.Batch
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem scalar71_0 (j : Fin 24) : ScalarOK certified71_0 71 j.val (pick71_0[j.val]!) (momentCap 71 (pick71_0[j.val]!)) := by
  have h : ∀ k : Fin 24, IntOK certified71_0 71 k.val (pick71_0[k.val]!) (momentCap 71 (pick71_0[k.val]!)) := by decide +kernel
  exact intOK_sound (h j)
theorem scalar71_1 (j : Fin 24) : ScalarOK certified71_1 71 j.val (pick71_1[j.val]!) (momentCap 71 (pick71_1[j.val]!)) := by
  have h : ∀ k : Fin 24, IntOK certified71_1 71 k.val (pick71_1[k.val]!) (momentCap 71 (pick71_1[k.val]!)) := by decide +kernel
  exact intOK_sound (h j)
theorem scalar71_2 (j : Fin 24) : ScalarOK certified71_2 71 j.val (pick71_2[j.val]!) (momentCap 71 (pick71_2[j.val]!)) := by
  have h : ∀ k : Fin 24, IntOK certified71_2 71 k.val (pick71_2[k.val]!) (momentCap 71 (pick71_2[k.val]!)) := by decide +kernel
  exact intOK_sound (h j)
theorem scalar71_3 (j : Fin 24) : ScalarOK certified71_3 71 j.val (pick71_3[j.val]!) (momentCap 71 (pick71_3[j.val]!)) := by
  have h : ∀ k : Fin 24, IntOK certified71_3 71 k.val (pick71_3[k.val]!) (momentCap 71 (pick71_3[k.val]!)) := by decide +kernel
  exact intOK_sound (h j)
end GBLinnikShortQ4Core

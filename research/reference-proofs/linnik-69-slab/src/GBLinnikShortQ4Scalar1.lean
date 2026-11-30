import GBLinnikShortQ4ScalarsData
import GBLinnikShortQ4ScalarInt
namespace GBLinnikShortQ4Core
open GBLinnikPolygon.Batch
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem scalar71_4 (j : Fin 24) : ScalarOK certified71_4 71 j.val (pick71_4[j.val]!) (momentCap 71 (pick71_4[j.val]!)) := by
  have h : ∀ k : Fin 24, IntOK certified71_4 71 k.val (pick71_4[k.val]!) (momentCap 71 (pick71_4[k.val]!)) := by decide +kernel
  exact intOK_sound (h j)
theorem scalar71_5 (j : Fin 24) : ScalarOK certified71_5 71 j.val (pick71_5[j.val]!) (momentCap 71 (pick71_5[j.val]!)) := by
  have h : ∀ k : Fin 24, IntOK certified71_5 71 k.val (pick71_5[k.val]!) (momentCap 71 (pick71_5[k.val]!)) := by decide +kernel
  exact intOK_sound (h j)
theorem scalar72_0 (j : Fin 24) : ScalarOK certified72_0 72 j.val (pick72_0[j.val]!) (momentCap 72 (pick72_0[j.val]!)) := by
  have h : ∀ k : Fin 24, IntOK certified72_0 72 k.val (pick72_0[k.val]!) (momentCap 72 (pick72_0[k.val]!)) := by decide +kernel
  exact intOK_sound (h j)
theorem scalar72_1 (j : Fin 24) : ScalarOK certified72_1 72 j.val (pick72_1[j.val]!) (momentCap 72 (pick72_1[j.val]!)) := by
  have h : ∀ k : Fin 24, IntOK certified72_1 72 k.val (pick72_1[k.val]!) (momentCap 72 (pick72_1[k.val]!)) := by decide +kernel
  exact intOK_sound (h j)
end GBLinnikShortQ4Core

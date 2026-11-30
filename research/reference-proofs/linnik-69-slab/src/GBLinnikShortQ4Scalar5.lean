import GBLinnikShortQ4ScalarsData
import GBLinnikShortQ4ScalarInt
namespace GBLinnikShortQ4Core
open GBLinnikPolygon.Batch
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem scalar76_0 (j : Fin 24) : ScalarOK certified76_0 76 j.val (pick76_0[j.val]!) (momentCap 76 (pick76_0[j.val]!)) := by
  have h : ∀ k : Fin 24, IntOK certified76_0 76 k.val (pick76_0[k.val]!) (momentCap 76 (pick76_0[k.val]!)) := by decide +kernel
  exact intOK_sound (h j)
theorem scalar76_1 (j : Fin 24) : ScalarOK certified76_1 76 j.val (pick76_1[j.val]!) (momentCap 76 (pick76_1[j.val]!)) := by
  have h : ∀ k : Fin 24, IntOK certified76_1 76 k.val (pick76_1[k.val]!) (momentCap 76 (pick76_1[k.val]!)) := by decide +kernel
  exact intOK_sound (h j)
theorem scalar77_0 (j : Fin 24) : ScalarOK certified77_0 77 j.val (pick77_0[j.val]!) (momentCap 77 (pick77_0[j.val]!)) := by
  have h : ∀ k : Fin 24, IntOK certified77_0 77 k.val (pick77_0[k.val]!) (momentCap 77 (pick77_0[k.val]!)) := by decide +kernel
  exact intOK_sound (h j)
theorem scalar77_1 (j : Fin 24) : ScalarOK certified77_1 77 j.val (pick77_1[j.val]!) (momentCap 77 (pick77_1[j.val]!)) := by
  have h : ∀ k : Fin 24, IntOK certified77_1 77 k.val (pick77_1[k.val]!) (momentCap 77 (pick77_1[k.val]!)) := by decide +kernel
  exact intOK_sound (h j)
end GBLinnikShortQ4Core

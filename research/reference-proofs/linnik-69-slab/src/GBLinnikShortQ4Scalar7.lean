import GBLinnikShortQ4ScalarsData
import GBLinnikShortQ4ScalarInt
namespace GBLinnikShortQ4Core
open GBLinnikPolygon.Batch
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem scalar80_0 (j : Fin 24) : ScalarOK certified80_0 80 j.val (pick80_0[j.val]!) (momentCap 80 (pick80_0[j.val]!)) := by
  have h : ∀ k : Fin 24, IntOK certified80_0 80 k.val (pick80_0[k.val]!) (momentCap 80 (pick80_0[k.val]!)) := by decide +kernel
  exact intOK_sound (h j)
theorem scalar80_1 (j : Fin 24) : ScalarOK certified80_1 80 j.val (pick80_1[j.val]!) (momentCap 80 (pick80_1[j.val]!)) := by
  have h : ∀ k : Fin 24, IntOK certified80_1 80 k.val (pick80_1[k.val]!) (momentCap 80 (pick80_1[k.val]!)) := by decide +kernel
  exact intOK_sound (h j)
theorem scalar81_0 (j : Fin 24) : ScalarOK certified81_0 81 j.val (pick81_0[j.val]!) (momentCap 81 (pick81_0[j.val]!)) := by
  have h : ∀ k : Fin 24, IntOK certified81_0 81 k.val (pick81_0[k.val]!) (momentCap 81 (pick81_0[k.val]!)) := by decide +kernel
  exact intOK_sound (h j)
theorem scalar81_1 (j : Fin 24) : ScalarOK certified81_1 81 j.val (pick81_1[j.val]!) (momentCap 81 (pick81_1[j.val]!)) := by
  have h : ∀ k : Fin 24, IntOK certified81_1 81 k.val (pick81_1[k.val]!) (momentCap 81 (pick81_1[k.val]!)) := by decide +kernel
  exact intOK_sound (h j)
end GBLinnikShortQ4Core

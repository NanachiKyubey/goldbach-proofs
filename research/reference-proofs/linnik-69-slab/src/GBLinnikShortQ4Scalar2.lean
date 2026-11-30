import GBLinnikShortQ4ScalarsData
import GBLinnikShortQ4ScalarInt
namespace GBLinnikShortQ4Core
open GBLinnikPolygon.Batch
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem scalar72_2 (j : Fin 24) : ScalarOK certified72_2 72 j.val (pick72_2[j.val]!) (momentCap 72 (pick72_2[j.val]!)) := by
  have h : ∀ k : Fin 24, IntOK certified72_2 72 k.val (pick72_2[k.val]!) (momentCap 72 (pick72_2[k.val]!)) := by decide +kernel
  exact intOK_sound (h j)
theorem scalar72_3 (j : Fin 24) : ScalarOK certified72_3 72 j.val (pick72_3[j.val]!) (momentCap 72 (pick72_3[j.val]!)) := by
  have h : ∀ k : Fin 24, IntOK certified72_3 72 k.val (pick72_3[k.val]!) (momentCap 72 (pick72_3[k.val]!)) := by decide +kernel
  exact intOK_sound (h j)
theorem scalar73_0 (j : Fin 24) : ScalarOK certified73_0 73 j.val (pick73_0[j.val]!) (momentCap 73 (pick73_0[j.val]!)) := by
  have h : ∀ k : Fin 24, IntOK certified73_0 73 k.val (pick73_0[k.val]!) (momentCap 73 (pick73_0[k.val]!)) := by decide +kernel
  exact intOK_sound (h j)
theorem scalar73_1 (j : Fin 24) : ScalarOK certified73_1 73 j.val (pick73_1[j.val]!) (momentCap 73 (pick73_1[j.val]!)) := by
  have h : ∀ k : Fin 24, IntOK certified73_1 73 k.val (pick73_1[k.val]!) (momentCap 73 (pick73_1[k.val]!)) := by decide +kernel
  exact intOK_sound (h j)
end GBLinnikShortQ4Core

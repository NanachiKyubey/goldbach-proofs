import GBLinnikShortQ4ScalarsData
import GBLinnikShortQ4ScalarInt
namespace GBLinnikShortQ4Core
open GBLinnikPolygon.Batch
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem scalar84_0 (j : Fin 24) : ScalarOK certified84_0 84 j.val (pick84_0[j.val]!) (momentCap 84 (pick84_0[j.val]!)) := by
  have h : ∀ k : Fin 24, IntOK certified84_0 84 k.val (pick84_0[k.val]!) (momentCap 84 (pick84_0[k.val]!)) := by decide +kernel
  exact intOK_sound (h j)
theorem scalar84_1 (j : Fin 24) : ScalarOK certified84_1 84 j.val (pick84_1[j.val]!) (momentCap 84 (pick84_1[j.val]!)) := by
  have h : ∀ k : Fin 24, IntOK certified84_1 84 k.val (pick84_1[k.val]!) (momentCap 84 (pick84_1[k.val]!)) := by decide +kernel
  exact intOK_sound (h j)
theorem scalar85_0 (j : Fin 24) : ScalarOK certified85_0 85 j.val (pick85_0[j.val]!) (momentCap 85 (pick85_0[j.val]!)) := by
  have h : ∀ k : Fin 24, IntOK certified85_0 85 k.val (pick85_0[k.val]!) (momentCap 85 (pick85_0[k.val]!)) := by decide +kernel
  exact intOK_sound (h j)
theorem scalar85_1 (j : Fin 24) : ScalarOK certified85_1 85 j.val (pick85_1[j.val]!) (momentCap 85 (pick85_1[j.val]!)) := by
  have h : ∀ k : Fin 24, IntOK certified85_1 85 k.val (pick85_1[k.val]!) (momentCap 85 (pick85_1[k.val]!)) := by decide +kernel
  exact intOK_sound (h j)
end GBLinnikShortQ4Core

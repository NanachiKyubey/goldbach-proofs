import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock140000_140800 : batchVector 140000 140800 = #v[325, 4366913720, 613122537906607, 302781344675806, 459818602801836, 224340482656334, 506925866394310, 248764598940115, 378698258409165, 186963520385903] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock140800_141600 : batchVector 140800 141600 = #v[326, 4275647732, 603723722684423, 307925713418234, 454550193237702, 233833426564137, 506578463478744, 255848163655527, 378577255196727, 194788804026740] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

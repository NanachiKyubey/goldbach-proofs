import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock167200_168000 : batchVector 167200 168000 = #v[323, 3561777461, 596957030269710, 303891095783999, 452993691684489, 229146456629906, 498343180372967, 253489406341827, 373060158980999, 190416306951519] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock168000_168800 : batchVector 168000 168800 = #v[324, 3594900495, 605373342469917, 301615071716602, 449040812969221, 224799796431369, 505034160603913, 250869625274449, 378351299224237, 189686539896631] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock80000_80800 : batchVector 80000 80800 = #v[324, 7537802682, 606101101628595, 302391593666087, 460518381886246, 226358238140449, 501222341501605, 253918690115538, 380798254002852, 187462715494884] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock80800_81600 : batchVector 80800 81600 = #v[324, 7472824552, 606802483101835, 303027363756088, 452115633655652, 224941349075677, 510097942980111, 248804403908624, 378058643788243, 186347781246470] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

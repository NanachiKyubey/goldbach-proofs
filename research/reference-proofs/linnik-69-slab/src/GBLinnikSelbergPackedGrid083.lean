import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock149600_150400 : batchVector 149600 150400 = #v[323, 4016551350, 602488651698321, 301290670962825, 453019545380500, 227409660003757, 508892269563649, 252417616784064, 383312653888459, 188406461114351] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock150400_151200 : batchVector 150400 151200 = #v[323, 4028136412, 607434089071268, 301924097867510, 458377453756556, 223962941872494, 499117952842425, 249247217673340, 378040028149021, 185245246412220] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

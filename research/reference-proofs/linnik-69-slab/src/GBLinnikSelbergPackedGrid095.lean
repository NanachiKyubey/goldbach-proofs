import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock168800_169600 : batchVector 168800 169600 = #v[327, 3615900658, 611791016103612, 305197674763160, 454800893888376, 226570934455480, 514504220341019, 259355437281853, 381752549676475, 190949746384863] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock169600_170400 : batchVector 169600 170400 = #v[323, 3524866434, 599224238603001, 305403119291875, 443952304583028, 228107876542161, 498600864853826, 252875723994591, 372555575621064, 190789820710272] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

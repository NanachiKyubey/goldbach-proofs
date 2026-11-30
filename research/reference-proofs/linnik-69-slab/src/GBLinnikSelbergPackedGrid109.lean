import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock191200_192000 : batchVector 191200 192000 = #v[325, 3140484143, 601739526856178, 302233309298681, 453835615525211, 232470435485381, 506168972482357, 251085601629622, 377380230106184, 193430208687645] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock192000_192800 : batchVector 192000 192800 = #v[324, 3127651970, 601775082192201, 304557205549108, 448015991150383, 227438016991036, 501113407925072, 253098263417419, 374550277120016, 188422069085373] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

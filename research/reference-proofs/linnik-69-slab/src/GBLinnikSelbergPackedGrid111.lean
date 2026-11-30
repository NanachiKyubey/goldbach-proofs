import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock194400_195200 : batchVector 194400 195200 = #v[327, 3167181238, 616951425215325, 303202641941455, 461663416972656, 224309752935043, 518374258353910, 253020187474782, 385594839132840, 188554267552274] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock195200_196000 : batchVector 195200 196000 = #v[325, 3111468202, 608602750722088, 301932860053688, 460432683870349, 225357872930381, 514467177430662, 250134113731140, 385868273153688, 186122758251990] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

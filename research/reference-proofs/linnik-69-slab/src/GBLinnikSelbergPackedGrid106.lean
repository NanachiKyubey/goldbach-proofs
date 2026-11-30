import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock186400_187200 : batchVector 186400 187200 = #v[321, 3196177050, 597051266366585, 295706440252832, 454461929011003, 225617629192141, 499694127011212, 250388999903882, 379802915667917, 187595141336247] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock187200_188000 : batchVector 187200 188000 = #v[322, 3240109720, 607854821855105, 298900447399695, 455742450193239, 226149125865591, 492787747253680, 244495296016310, 376962684203963, 187007744845451] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

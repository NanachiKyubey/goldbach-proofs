import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock73600_74400 : batchVector 73600 74400 = #v[323, 8077395965, 597721870088198, 301584278696759, 455285452381900, 226533588058379, 499412646930733, 252982888694173, 385188250909900, 190853602893659] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock74400_75200 : batchVector 74400 75200 = #v[328, 8183187002, 612083416798059, 309160464574997, 455177244821282, 229764319575908, 511707032947061, 256323599764727, 384348496347793, 191259885864097] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

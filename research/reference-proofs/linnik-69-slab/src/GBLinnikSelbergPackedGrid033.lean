import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock70400_71200 : batchVector 70400 71200 = #v[326, 8658925038, 613050869813312, 305788588486228, 457450553172783, 226056422273710, 503687459944044, 254873719709384, 383194678789374, 187361909472515] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock71200_72000 : batchVector 71200 72000 = #v[326, 8487397631, 607670977131625, 300902998450001, 459469749756433, 228789281036317, 512480473306267, 253962131981068, 381378498203666, 191927108837038] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

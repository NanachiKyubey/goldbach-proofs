import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock199200_200000 : batchVector 199200 200000 = #v[325, 3073903347, 613559492338750, 300877095259078, 457420825153668, 222209750896832, 503641309828574, 252256900189874, 377958966730723, 188382887080833] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock200000_200800 : batchVector 200000 200800 = #v[325, 2977056843, 596606567275411, 307687966493566, 455286197483755, 229077575468121, 500865562201292, 257757485866248, 387065930429556, 191804516701168] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

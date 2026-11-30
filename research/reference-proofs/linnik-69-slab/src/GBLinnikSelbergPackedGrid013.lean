import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock38400_39200 : batchVector 38400 39200 = #v[322, 15481319806, 600587081968356, 301118992293336, 444566845623532, 225252325736793, 507431060320060, 254137382363462, 375409020529233, 188192820347475] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock39200_40000 : batchVector 39200 40000 = #v[324, 15467272707, 612456581233005, 300637186310510, 457380144442707, 225365251084886, 505572840139355, 248942639672484, 379427513453049, 186679157386815] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

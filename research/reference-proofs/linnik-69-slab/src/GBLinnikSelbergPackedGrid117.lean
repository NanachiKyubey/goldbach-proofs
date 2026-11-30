import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock204000_204800 : batchVector 204000 204800 = #v[327, 2986255219, 610372882344117, 306442598684121, 450183550080081, 231770707336065, 509786471889645, 254678203011144, 379085573145189, 194737697083246] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock204800_205600 : batchVector 204800 205600 = #v[324, 2965131300, 608438813460818, 304862920898358, 455617784667040, 223945491697346, 505393747623298, 252710826836293, 380438080621443, 184673125470091] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock28800_29600 : batchVector 28800 29600 = #v[329, 21201059408, 619127719903191, 303431991205266, 462443234597994, 232018655304878, 519220322164375, 254305810089471, 385992817539475, 192248366567000] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock29600_30400 : batchVector 29600 30400 = #v[322, 19817120905, 594429239623577, 304797637242439, 455392614097316, 224507266709895, 496124734454319, 253925040734754, 376194658867524, 185691398077619] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

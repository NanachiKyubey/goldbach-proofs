import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock89600_90000 : batchVector 89600 90000 = #v[161, 3344317629, 300317950016983, 153920461209950, 221540956391695, 114108975392523, 243166382323637, 126349259489928, 179748105106119, 94880115811265] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock90000_90800 : batchVector 90000 90800 = #v[325, 6793995526, 614171594263035, 300509983148665, 455540824602727, 225183882149961, 513140958081131, 251614877653560, 383453395957842, 191199387973263] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

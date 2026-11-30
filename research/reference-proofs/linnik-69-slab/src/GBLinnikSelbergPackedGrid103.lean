import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock181600_182400 : batchVector 181600 182400 = #v[324, 3338489111, 607594966018634, 298285543323733, 459721942550628, 226254356853061, 509656745631769, 249095920438876, 380821234681388, 189094158675314] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock182400_183200 : batchVector 182400 183200 = #v[325, 3304507755, 604079317263566, 306130552416878, 449731688637114, 230244683181071, 496358340629108, 253770866147238, 371761784074660, 192899129490750] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

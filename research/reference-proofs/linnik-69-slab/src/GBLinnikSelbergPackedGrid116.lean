import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock202400_203200 : batchVector 202400 203200 = #v[323, 2972594838, 602854121174987, 301614698737119, 452104798436938, 224341979411378, 503165098885379, 252673035483178, 376887704156940, 185857736391131] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock203200_204000 : batchVector 203200 204000 = #v[323, 2938996674, 598356777373736, 299137979780051, 460761197771743, 228134009635749, 496545898872382, 251099929319187, 379170638707019, 191930997226233] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

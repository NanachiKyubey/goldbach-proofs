import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock84800_85600 : batchVector 84800 85600 = #v[320, 6987675206, 595310638348757, 296789879947958, 455816063357037, 224203744114384, 496814822825470, 248487754353006, 382180411864752, 186727129032008] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock85600_86400 : batchVector 85600 86400 = #v[322, 7053450073, 606588118248107, 300401170955709, 443811471110715, 223408851324765, 506230212060835, 250712609550184, 373722457029400, 188766923015275] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

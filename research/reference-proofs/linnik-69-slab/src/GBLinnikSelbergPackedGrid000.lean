import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock18000_18800 : batchVector 18000 18800 = #v[322, 33070789608, 608216423444099, 298084685160993, 453126981031904, 226423344465761, 502929429457781, 247502174156310, 375389980532217, 189229859557481] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock18800_19600 : batchVector 18800 19600 = #v[324, 31457814950, 603831556227040, 301733905705179, 458208240084814, 225671467413912, 508497945601344, 250451732930893, 382671579208988, 187108032098993] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

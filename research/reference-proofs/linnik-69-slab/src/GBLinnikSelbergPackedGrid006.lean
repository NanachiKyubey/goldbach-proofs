import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock27200_28000 : batchVector 27200 28000 = #v[322, 21564349726, 594917359294503, 302965130332344, 453995408153251, 223707628253565, 498682162684125, 253001080724626, 380781453993219, 189711181249449] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock28000_28800 : batchVector 28000 28800 = #v[324, 21441150930, 608836595785247, 303544657662757, 449857615798804, 226739050669472, 509379462621015, 250853088458161, 377189451584118, 186731971347827] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

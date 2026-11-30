import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock32000_32800 : batchVector 32000 32800 = #v[322, 18670931451, 604858228787840, 301638360335719, 449444935676355, 224878665111550, 505035935884182, 251572290419575, 373566471651332, 184665214991330] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock32800_33600 : batchVector 32800 33600 = #v[326, 18190235129, 603927954323015, 305138751858875, 453634373314249, 231169887874232, 500549527175667, 255532320057741, 386071385947561, 194100134920619] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

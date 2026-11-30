import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock64000_64800 : batchVector 64000 64800 = #v[320, 9475051456, 610147599923005, 293204881457824, 448171090258643, 220693547842299, 503204177063511, 243856609528483, 376716431804154, 184147958792959] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock64800_65600 : batchVector 64800 65600 = #v[329, 9385115935, 611893044219648, 309778754096806, 459498775563402, 233026521829421, 512089628964823, 258503833240708, 378755261025190, 193788811252334] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

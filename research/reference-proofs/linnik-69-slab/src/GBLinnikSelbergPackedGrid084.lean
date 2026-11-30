import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock151200_152000 : batchVector 151200 152000 = #v[325, 4032611155, 611331628133305, 301140933790236, 453352590479865, 228995630522355, 511587839105933, 251549563149150, 381332546678182, 191430116697908] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock152000_152800 : batchVector 152000 152800 = #v[324, 3933400894, 599439197468775, 306491478127639, 447044331593570, 226456904563710, 502383892317608, 255767725218190, 376138963654322, 187863778512167] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

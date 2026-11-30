import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock43200_44000 : batchVector 43200 44000 = #v[327, 14056039320, 612831640543844, 304605446591496, 458639307639625, 226867551101264, 518027704393893, 256110878280412, 383793729870472, 191297768029491] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock44000_44800 : batchVector 44000 44800 = #v[326, 13771315380, 611465964240451, 302360030320917, 463933328553341, 227510589592920, 511725967736427, 250711530194914, 386363649735232, 190998994265003] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

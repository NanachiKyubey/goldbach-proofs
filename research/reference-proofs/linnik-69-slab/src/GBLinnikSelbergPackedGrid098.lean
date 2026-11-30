import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock173600_174400 : batchVector 173600 174400 = #v[321, 3428164717, 596514867678383, 301188103739456, 447158822399438, 222482975360887, 506393896849049, 252512308178347, 376483799551059, 186244668566231] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock174400_175200 : batchVector 174400 175200 = #v[326, 3491182021, 610256860983482, 304660605888822, 456720038011188, 232022748628296, 498708860815568, 252188882763554, 379824168277964, 191515923644430] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

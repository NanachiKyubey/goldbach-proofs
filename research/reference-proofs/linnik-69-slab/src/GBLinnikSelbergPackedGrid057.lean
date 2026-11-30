import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock108400_109200 : batchVector 108400 109200 = #v[324, 5584344661, 607614484552647, 302790941838880, 451057321804797, 227963914745849, 498583918923615, 250547463579995, 377132667045807, 188597007938372] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock109200_110000 : batchVector 109200 110000 = #v[323, 5430283430, 595215131645309, 304382892365128, 451724151445993, 228872604277059, 501449127184267, 250531575113599, 372979098941058, 190042238981637] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

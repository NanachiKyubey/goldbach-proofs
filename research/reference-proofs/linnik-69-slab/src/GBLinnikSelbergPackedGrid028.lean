import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock62400_63200 : batchVector 62400 63200 = #v[325, 9761553096, 613032273725288, 299963608768108, 457794647968638, 225822924045952, 515694644319050, 253736337021269, 386734893468767, 191826704332069] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock63200_64000 : batchVector 63200 64000 = #v[326, 9553934923, 607608897767117, 307975406422791, 459626345821007, 228460550949820, 505851876368631, 253917795058569, 377678854748397, 187189329415606] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock138800_139600 : batchVector 138800 139600 = #v[321, 4301069624, 598673602845863, 299536619901834, 453381737983130, 225160333936768, 504494174770206, 249450781767099, 376180766042208, 185042385899032] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock139600_140000 : batchVector 139600 140000 = #v[164, 2197843112, 307253144621259, 150981819416185, 232820231957053, 115543208119831, 257800759150071, 126404530159234, 196325779747789, 96076080888470] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

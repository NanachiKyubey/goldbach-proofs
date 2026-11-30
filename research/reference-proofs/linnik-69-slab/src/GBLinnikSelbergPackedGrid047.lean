import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock92400_93200 : batchVector 92400 93200 = #v[326, 6579119861, 610555908340635, 305500646494754, 451610676372291, 230612620026349, 502977666577530, 252446733641031, 377606980993977, 190085616125470] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock93200_94000 : batchVector 93200 94000 = #v[324, 6350334693, 594417085094074, 305311508152712, 454849319955222, 227205761502881, 498789842495011, 257272197086293, 379412206216887, 191185337467124] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

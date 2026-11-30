import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock156000_156800 : batchVector 156000 156800 = #v[325, 3924777600, 613841247594502, 301396922503793, 460636147159047, 229687398590928, 504456146792640, 254604449437443, 379777208151036, 190392855108250] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock156800_157600 : batchVector 156800 157600 = #v[321, 3745699864, 588832628208068, 299890749272653, 453823929132582, 229299959576236, 496871731262131, 249869868902271, 378741372538626, 189148067520426] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock188000_188800 : batchVector 188000 188800 = #v[323, 3194154138, 601804414387229, 302672354177234, 453155669938526, 225791174881608, 509763066927081, 251707255948944, 382066396909900, 187116315336047] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock188800_189600 : batchVector 188800 189600 = #v[324, 3143652115, 594790629728284, 302986238089600, 451359389268324, 230848436515234, 508063433412088, 253202684563995, 383840276574572, 193265184510905] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock183200_184000 : batchVector 183200 184000 = #v[324, 3312947967, 608283144529889, 299394369523571, 461119949901691, 226665946835382, 511843424947814, 252951868951892, 387117808450006, 187562572428551] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock184000_184800 : batchVector 184000 184800 = #v[325, 3311472144, 610641132582405, 306100767346882, 452740858643951, 225818932450915, 506798120001559, 253937184553836, 377985156712480, 188726696748570] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

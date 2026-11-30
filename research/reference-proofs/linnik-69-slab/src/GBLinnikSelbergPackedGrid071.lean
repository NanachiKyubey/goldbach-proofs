import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock130800_131600 : batchVector 130800 131600 = #v[324, 4560612509, 598334161114630, 304073462206401, 450138636355021, 231296988508485, 505472600399033, 257485505824015, 379730052044031, 192265506066616] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock131600_132400 : batchVector 131600 132400 = #v[324, 4611808092, 608745548280038, 301681243498554, 458212014805541, 222923029661064, 509764790322996, 249222036590201, 380710123561742, 184931551836677] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

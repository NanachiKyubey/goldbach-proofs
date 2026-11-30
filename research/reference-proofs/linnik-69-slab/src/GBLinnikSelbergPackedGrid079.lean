import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock143200_144000 : batchVector 143200 144000 = #v[322, 4170532988, 598883011222728, 301049614254981, 452124513641297, 226753541810252, 500128529659133, 249715501673114, 372917503369464, 187956644109890] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock144000_144800 : batchVector 144000 144800 = #v[324, 4132265628, 596693498107975, 305815070808800, 446612634019469, 230924543492242, 513503339626910, 255273351989615, 382795594875431, 192745732485649] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

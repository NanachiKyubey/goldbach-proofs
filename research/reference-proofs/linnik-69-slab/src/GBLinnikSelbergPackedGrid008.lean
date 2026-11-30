import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock30400_31200 : batchVector 30400 31200 = #v[325, 19516885866, 601024208154961, 306178026943709, 454468360148305, 230709735783463, 501549776147690, 248728392573124, 377164934085671, 188382997391879] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock31200_32000 : batchVector 31200 32000 = #v[319, 18936484848, 598329935692236, 296874961761898, 445306238786865, 221809744855544, 496226001289647, 248627816343161, 368013043213500, 189312732205424] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

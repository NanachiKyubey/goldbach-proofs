import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock49600_50400 : batchVector 49600 50400 = #v[327, 12324119614, 616166673548626, 301108867323604, 462513341876117, 230985276324421, 510202126789169, 250091826641237, 384234049436294, 191651240127868] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock50400_51200 : batchVector 50400 51200 = #v[324, 12028591537, 611059766335577, 303779851970807, 449068120927589, 226321006831011, 505863366163160, 252009242887746, 374493419019590, 189397775487531] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

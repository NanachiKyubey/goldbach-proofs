import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock192800_193600 : batchVector 192800 193600 = #v[320, 3070212723, 593151377962965, 297608511356689, 451495725230611, 228131875522958, 488915191171457, 249720140377878, 375743973197372, 192080444749038] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock193600_194400 : batchVector 193600 194400 = #v[321, 3035886325, 588936980291009, 302083079167162, 446865056453789, 228726236794097, 497332399878157, 252972766594154, 372763371273364, 190111231377635] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock218400_219200 : batchVector 218400 219200 = #v[323, 2777356619, 607692333191546, 297481839696122, 450601153896388, 227857101988309, 508799774539285, 251037732819451, 380258842708968, 188943066406606] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock219200_220000 : batchVector 219200 220000 = #v[326, 2742725088, 602289737873195, 308804725683924, 456771752471751, 227749996688508, 506360199393148, 256320200153151, 382507309803286, 189923858775737] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

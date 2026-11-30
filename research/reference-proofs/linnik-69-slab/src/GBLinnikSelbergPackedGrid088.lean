import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock157600_158400 : batchVector 157600 158400 = #v[326, 3920507024, 619439809270878, 300838720096701, 457350097477927, 224696781073204, 512438248240622, 250086717887591, 381502976653120, 188390176574879] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock158400_159200 : batchVector 158400 159200 = #v[325, 3789425502, 601775587123230, 304052991489583, 457136595392377, 231302608278884, 495680852388955, 253719606219968, 376486293440452, 191288669312028] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

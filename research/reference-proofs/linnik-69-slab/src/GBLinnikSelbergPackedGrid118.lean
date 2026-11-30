import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock205600_206400 : batchVector 205600 206400 = #v[325, 2962407227, 610255888054231, 302735807589731, 450627750476827, 228462371448105, 502754118676742, 252226094749676, 371145985153721, 189898695992176] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock206400_207200 : batchVector 206400 207200 = #v[323, 2910311411, 601869938508057, 302763562639641, 453267035934295, 228095054655280, 493941533414283, 249520146021740, 373655399925377, 187509075629143] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

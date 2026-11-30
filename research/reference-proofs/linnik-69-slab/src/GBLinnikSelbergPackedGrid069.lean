import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock127600_128400 : batchVector 127600 128400 = #v[325, 4705195788, 602257222077032, 301417515258774, 454473669981420, 230961298564515, 500560636448946, 253937948543617, 378012412455440, 193738217056281] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock128400_129200 : batchVector 128400 129200 = #v[324, 4716504247, 607451490914727, 302920256839589, 452996974401516, 227645200118273, 504666259923689, 251233462223798, 378896504940661, 190620291078247] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

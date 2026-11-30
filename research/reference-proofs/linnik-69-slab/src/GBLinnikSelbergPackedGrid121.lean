import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock210400_211200 : batchVector 210400 211200 = #v[321, 2802839921, 590844760046938, 300604338820728, 448445895014695, 225676162751083, 501093567272114, 249607943247168, 378789344440972, 187767440737509] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock211200_212000 : batchVector 211200 212000 = #v[328, 2901847684, 614021716059481, 307312083701381, 454848700446836, 230145312182071, 520673995127725, 255489684085444, 380419488072326, 190234473232561] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

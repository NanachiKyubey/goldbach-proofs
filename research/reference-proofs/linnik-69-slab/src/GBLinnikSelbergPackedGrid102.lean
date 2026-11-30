import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock180000_180800 : batchVector 180000 180800 = #v[327, 3423435103, 617586669398967, 302660183341678, 456212852981508, 225574973736988, 517408715633333, 252714671635017, 383706572719562, 188199388570487] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock180800_181600 : batchVector 180800 181600 = #v[325, 3328374218, 603114129153380, 306249903505068, 458457953513010, 230419403095516, 495967944577815, 253456677014241, 378981646597432, 189621969638541] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

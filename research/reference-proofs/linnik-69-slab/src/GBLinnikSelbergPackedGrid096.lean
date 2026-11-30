import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock170400_171200 : batchVector 170400 171200 = #v[325, 3574463834, 610519380244025, 304048274480213, 455060081275547, 226411229800186, 510614007694102, 251683891653730, 377132155258854, 189015678122317] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock171200_172000 : batchVector 171200 172000 = #v[324, 3478871945, 596964765434591, 302566295045859, 461115559195300, 230161100732310, 493095446484051, 255192910279725, 379287101062205, 189931125203600] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

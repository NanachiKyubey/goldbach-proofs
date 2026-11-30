import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock184800_185600 : batchVector 184800 185600 = #v[327, 3277864436, 607049501591762, 307640495231235, 457472712141924, 230545818025808, 511056334599905, 254173483181783, 382558048495364, 190439360603704] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock185600_186400 : batchVector 185600 186400 = #v[324, 3246133264, 603768622609995, 302332515621253, 460873666294327, 225061529027565, 506522410090869, 252252160517742, 386316998665892, 189897335261700] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

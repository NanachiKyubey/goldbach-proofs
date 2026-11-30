import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock119600_120400 : batchVector 119600 120400 = #v[323, 5002587780, 600314849784470, 300318807660222, 460515533885685, 224690207036796, 507914061894789, 248926434669702, 383831448559153, 189014536609425] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock120400_121200 : batchVector 120400 121200 = #v[322, 5022121407, 606649339330054, 298023436677513, 452336403096558, 226428834679134, 501730055899619, 250971268229894, 379226057744591, 189250911637897] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

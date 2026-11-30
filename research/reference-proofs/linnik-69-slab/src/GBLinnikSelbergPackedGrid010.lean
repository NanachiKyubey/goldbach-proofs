import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock33600_34400 : batchVector 33600 34400 = #v[324, 17768937322, 604038417541457, 300964440943071, 455941854566257, 229667698401762, 508960057914218, 253127699566536, 379662011480491, 191762806900033] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock34400_35200 : batchVector 34400 35200 = #v[326, 17364885830, 604284054607623, 302970700767288, 468220994546654, 227458949846908, 506345623751407, 253869436755521, 389756731391738, 190789300344951] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

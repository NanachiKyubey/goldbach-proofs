import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock129200_130000 : batchVector 129200 130000 = #v[327, 4752085822, 615859986534693, 304277859286920, 458339093015020, 223723782185177, 521350580479123, 254742190386756, 390225412350144, 186561111268216] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock130000_130800 : batchVector 130000 130800 = #v[321, 4640820772, 605162137988710, 296015841005327, 450071129436245, 226254145156307, 499393355351695, 246932430545948, 370689121408118, 186690992084368] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

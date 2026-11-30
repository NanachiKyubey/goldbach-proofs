import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock54400_55200 : batchVector 54400 55200 = #v[325, 11115608701, 609187129695150, 301377969551560, 453610704685662, 229596776548836, 506884233025329, 252714481999192, 375042842100764, 190614476728408] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock55200_56000 : batchVector 55200 56000 = #v[321, 10670220631, 593281071373215, 299900156449718, 450354563237072, 226131707097558, 494469242535685, 254397195206758, 378315992469934, 190224574457905] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

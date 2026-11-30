import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock65600_66400 : batchVector 65600 66400 = #v[321, 9059642150, 597937441686947, 299230263943591, 448122330179494, 223579041187103, 499463380367912, 252785367311754, 374643445084316, 186720396560786] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock66400_67200 : batchVector 66400 67200 = #v[323, 8915057481, 595480611369644, 304636728072175, 454431255357924, 229216669547132, 503098335039042, 251467057829544, 377220717531291, 191218737808470] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

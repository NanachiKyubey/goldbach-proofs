import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock159200_160000 : batchVector 159200 160000 = #v[322, 3782410261, 603681994597524, 300086329905308, 456447432987590, 221596057656287, 503304952773832, 254401414152963, 382889008652529, 187941067742342] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock160000_160800 : batchVector 160000 160800 = #v[323, 3766124709, 604087126627137, 305403948625443, 453537457616157, 229629362385424, 495521578158447, 249570179718523, 375978929758620, 189113003601537] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock106800_107600 : batchVector 106800 107600 = #v[325, 5640962694, 604705405952452, 300262401726303, 454386183271821, 228812312579133, 506046021862065, 255193944221127, 379469677407534, 193459228361924] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock107600_108400 : batchVector 107600 108400 = #v[327, 5745856471, 620543232264253, 305484409384915, 460402790711313, 223812642119757, 515568124056231, 252890013270046, 386119959503773, 186409314257407] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

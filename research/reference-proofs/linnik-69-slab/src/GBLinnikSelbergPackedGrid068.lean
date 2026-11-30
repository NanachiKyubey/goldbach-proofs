import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock126000_126800 : batchVector 126000 126800 = #v[330, 4942160777, 624689264587549, 305277646061320, 464273770347442, 230460432060323, 518681102197899, 255393568626067, 385810608462204, 192946393708329] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock126800_127600 : batchVector 126800 127600 = #v[323, 4734186880, 602203398609203, 305538374113455, 454040485046562, 224543495261667, 501731925785332, 253292804802798, 375423674177582, 187141027212259] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

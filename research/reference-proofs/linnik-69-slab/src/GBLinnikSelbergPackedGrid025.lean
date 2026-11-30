import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock57600_58400 : batchVector 57600 58400 = #v[324, 10423721252, 604515920575704, 305208923102575, 453067281807230, 225646029258513, 498384136938966, 252981889565308, 370738926044118, 188819373485939] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock58400_59200 : batchVector 58400 59200 = #v[319, 10109577623, 594455549091741, 296755252373312, 447258384074269, 223086459488739, 496758902977083, 251609156825382, 379919662929770, 185571833304453] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock146400_147200 : batchVector 146400 147200 = #v[324, 4161222356, 610862379974165, 302067163534558, 450132834988731, 224860599751162, 505576765934922, 251664671970962, 373843151728721, 187751573047765] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock147200_148000 : batchVector 147200 148000 = #v[329, 4195938687, 619320842656616, 307012855517911, 460231645944164, 226832683850277, 519074897393485, 256629159816202, 387293914870176, 188820698416637] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

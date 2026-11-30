import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock56000_56800 : batchVector 56000 56800 = #v[321, 10462617947, 590032508311810, 301390910468375, 458826182021460, 222771801337268, 501512683147195, 251679486416021, 384323752081988, 187077772510057] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock56800_57600 : batchVector 56800 57600 = #v[326, 10705074029, 612263675380119, 306116308546440, 452846252581583, 230935286667045, 508546653947601, 252652962809938, 375965634839045, 190256682521153] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock212000_212800 : batchVector 212000 212800 = #v[320, 2845357804, 604352333175375, 298601992091470, 455460079711887, 220495060687171, 497287865021122, 244941611929075, 374179897060769, 184951215350404] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock212800_213600 : batchVector 212800 213600 = #v[321, 2825087594, 602298086823510, 297392294807110, 445494116918254, 226993257386826, 496524086938645, 249433491945060, 368708784615322, 186036752748097] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

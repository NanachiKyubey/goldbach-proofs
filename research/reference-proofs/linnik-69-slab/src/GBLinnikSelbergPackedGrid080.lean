import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock144800_145600 : batchVector 144800 145600 = #v[323, 4150524215, 602638186737486, 303940477333201, 449569707082903, 222326384413467, 506815596438277, 251577549733575, 376217674679944, 185423862425827] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock145600_146400 : batchVector 145600 146400 = #v[326, 4171599549, 609025873134533, 304892970172577, 461255234245620, 232086567018520, 499883258878695, 251797235924597, 381382159552319, 191786158780817] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

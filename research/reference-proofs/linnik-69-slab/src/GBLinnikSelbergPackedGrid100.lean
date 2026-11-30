import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock176800_177600 : batchVector 176800 177600 = #v[323, 3413160586, 604813814807074, 302496773666141, 452723262527451, 226785497640680, 507590823964680, 249578050636627, 378974456304803, 189337578568302] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock177600_178400 : batchVector 177600 178400 = #v[324, 3387988723, 603057185155553, 303450205341658, 457935786332486, 230646292183404, 492161531468731, 250221025357911, 381354797232284, 190706988221795] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

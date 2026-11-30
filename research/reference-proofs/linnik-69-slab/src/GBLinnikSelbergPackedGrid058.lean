import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock110000_110800 : batchVector 110000 110800 = #v[321, 5376343843, 593541930925034, 297670791332265, 453996792293089, 226499741038882, 499406342423589, 249497575874323, 383881186654145, 188319790861862] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock110800_111600 : batchVector 110800 111600 = #v[328, 5521295817, 613952410751035, 305419427118950, 460764475210871, 231044397697337, 516536824528518, 256136524185610, 382340776855352, 193740162612109] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

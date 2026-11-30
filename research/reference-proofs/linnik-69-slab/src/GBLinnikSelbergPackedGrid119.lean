import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock207200_208000 : batchVector 207200 208000 = #v[324, 2890094485, 599988028576763, 309094310973215, 448379519896911, 228071640869018, 498959415303462, 256296092066323, 369310380122187, 190225814024183] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock208000_208800 : batchVector 208000 208800 = #v[327, 2949088351, 614591399608229, 301108622716292, 462868528309120, 227096905731542, 519601724260438, 253938385127825, 387631486269187, 192672248554207] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

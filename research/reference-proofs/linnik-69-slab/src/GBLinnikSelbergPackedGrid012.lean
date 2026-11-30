import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock36800_37600 : batchVector 36800 37600 = #v[322, 16065879522, 597659990774910, 305345846636218, 447044237232894, 226492578773965, 498941176402356, 253227322862234, 367939761127008, 186948507226762] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock37600_38400 : batchVector 37600 38400 = #v[326, 15968960688, 606773687987503, 306857433683189, 456480557019044, 227517214744508, 513908418423864, 253448652209814, 385499761895022, 188953692024475] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

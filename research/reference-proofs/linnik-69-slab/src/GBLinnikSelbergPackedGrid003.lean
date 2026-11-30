import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock22800_23600 : batchVector 22800 23600 = #v[326, 26526769707, 615315309458746, 302731301580776, 464555586937674, 225888372823037, 502637716552976, 250249745704382, 383372121802895, 188461838725586] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock23600_24000 : batchVector 23600 24000 = #v[163, 12529243838, 298165251469453, 155103008212637, 226583189170289, 116871874412414, 250679383001093, 129028260419462, 190839975838712, 95477559533799] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

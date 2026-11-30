import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock41600_42400 : batchVector 41600 42400 = #v[324, 14342070821, 602341701412668, 305841870781863, 459549663879474, 226472102750270, 494397478274887, 255431542981943, 387454655787592, 188997199050887] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock42400_43200 : batchVector 42400 43200 = #v[325, 14209277767, 608024264130503, 304180859331586, 451799673206047, 227680829134929, 502366397848183, 250535957235160, 376562206375356, 188377484011288] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

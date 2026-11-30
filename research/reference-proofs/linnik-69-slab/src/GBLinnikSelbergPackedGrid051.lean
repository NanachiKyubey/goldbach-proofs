import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock98800_99600 : batchVector 98800 99600 = #v[326, 6220751625, 617087108533408, 303374692766216, 455909010567848, 224770163323464, 506631012118608, 250799338421321, 382741446256967, 187393787729674] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock99600_100400 : batchVector 99600 100400 = #v[325, 6097052208, 609701776940170, 302134990092632, 457436396803674, 227806101815291, 508707828064422, 253668992477019, 381487484412940, 188864657494949] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

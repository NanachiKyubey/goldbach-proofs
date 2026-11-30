import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock164000_164800 : batchVector 164000 164800 = #v[325, 3704531480, 609014529662082, 301912188775123, 461617331552000, 224305208705189, 513953429302204, 255297911271956, 383232860489315, 187358614812314] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock164800_165600 : batchVector 164800 165600 = #v[325, 3718885231, 614353050998717, 302659304140907, 457781570335114, 225766399780717, 506110606336932, 248414029527275, 379249278329791, 186205651965243] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

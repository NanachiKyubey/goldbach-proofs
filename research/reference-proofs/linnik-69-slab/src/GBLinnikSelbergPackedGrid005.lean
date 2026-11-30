import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock25600_26400 : batchVector 25600 26400 = #v[324, 23527281656, 611684112536644, 297643765942439, 453907414035215, 225044854592604, 512050416055816, 250197457494494, 382874110482512, 189896724868372] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock26400_27200 : batchVector 26400 27200 = #v[324, 22461456083, 601894012197856, 304596138148477, 450930280273262, 229335462830319, 495983730209343, 254977157990845, 373657403263847, 191928615320629] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

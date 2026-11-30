import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock46400_47200 : batchVector 46400 47200 = #v[326, 13062571488, 611335317706712, 302321615508562, 456103276757579, 226590702169605, 519187233740170, 254786084458966, 388496350355910, 189533262742620] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock47200_48000 : batchVector 47200 48000 = #v[324, 12751950674, 606954316526366, 303155541803379, 453863275209312, 229182221957497, 499074731558519, 251125503400182, 374628496098085, 189771918185848] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock141600_142400 : batchVector 141600 142400 = #v[325, 4272823691, 606736402790107, 303410218447490, 457519474289586, 226978596428545, 508263062529839, 253936476483863, 379299572809681, 189707994865059] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock142400_143200 : batchVector 142400 143200 = #v[324, 4265665457, 609125650781310, 300818606681783, 457815848416836, 226181032236640, 500058839011952, 251421942843622, 383813085315490, 189049767962330] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

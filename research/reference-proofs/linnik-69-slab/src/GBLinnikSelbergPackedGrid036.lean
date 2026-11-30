import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock75200_76000 : batchVector 75200 76000 = #v[322, 7943381031, 600486456577228, 299811678384975, 458170720713754, 223066228820720, 495877342577948, 250928953222149, 373610988299429, 187213359440896] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock76000_76800 : batchVector 76000 76800 = #v[322, 7960412873, 608170921823423, 296982203859064, 451830671590641, 226601542686334, 507393481728487, 247778087278761, 376711552232890, 187716111295135] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

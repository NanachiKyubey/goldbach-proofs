import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock86400_87200 : batchVector 86400 87200 = #v[325, 7101106972, 616379219986708, 301566229289902, 457285897727423, 227804349729555, 503012606710432, 246726464950366, 380150878430461, 188145228639410] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock87200_88000 : batchVector 87200 88000 = #v[326, 6855964909, 600643718003827, 307084388714799, 461232314111807, 226839681851501, 502883788632820, 258401075664484, 376610703191676, 191294687252062] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

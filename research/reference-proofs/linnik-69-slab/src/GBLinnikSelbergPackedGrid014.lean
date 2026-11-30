import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock40000_40800 : batchVector 40000 40800 = #v[324, 15087282600, 609508928687472, 303839524319767, 450876569586810, 226531041027838, 510522312200816, 252698250040770, 374092828491004, 190555896732866] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock40800_41600 : batchVector 40800 41600 = #v[328, 14929167133, 615041883854982, 302763164981626, 463709945933366, 231332360867605, 508008732958459, 252544915678431, 382319920763764, 191032172691847] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

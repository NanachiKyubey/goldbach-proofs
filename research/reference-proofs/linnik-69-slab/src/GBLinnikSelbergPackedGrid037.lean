import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock76800_77600 : batchVector 76800 77600 = #v[327, 7903291605, 610163228845670, 304296037649097, 456028140374186, 232245775592826, 504787705897142, 257114427608127, 383082465988314, 194637062919478] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock77600_78400 : batchVector 77600 78400 = #v[322, 7603786444, 593039161540728, 303039795045836, 451377794522141, 227043463414754, 500184070350974, 252081759940854, 377842674198679, 188386505788749] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock105200_106000 : batchVector 105200 106000 = #v[324, 5722725884, 604312311755437, 304534285141152, 449018410179171, 225816914504514, 502145312394236, 256719902411484, 382353926360286, 190149114242761] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock106000_106800 : batchVector 106000 106800 = #v[325, 5758338673, 612685825282441, 304402207038255, 458951157749639, 228089253223836, 504690527534342, 250034388946848, 373302681085335, 189054408540655] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

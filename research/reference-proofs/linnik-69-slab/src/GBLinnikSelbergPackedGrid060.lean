import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock113200_114000 : batchVector 113200 114000 = #v[326, 5398524571, 613263135162807, 303905613641034, 458745939262241, 228879790720294, 509478797462208, 253218051335915, 383639440099856, 190385667402322] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock114000_114800 : batchVector 114000 114800 = #v[324, 5368135354, 614094546174006, 296705512586396, 456011874441589, 223956714584982, 509053254017314, 252066667021381, 382009754702851, 189318450117097] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

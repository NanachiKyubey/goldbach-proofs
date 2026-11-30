import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock102000_102800 : batchVector 102000 102800 = #v[324, 5922398795, 606485812268172, 301361263400436, 458189524451375, 228764849239374, 500372192383026, 251191693729268, 380196344526295, 190949125560298] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock102800_103600 : batchVector 102800 103600 = #v[319, 5628067404, 580825701674277, 304366590815704, 446637211039547, 222972882704773, 490914660294839, 251923041934362, 379075865563325, 185864758574761] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

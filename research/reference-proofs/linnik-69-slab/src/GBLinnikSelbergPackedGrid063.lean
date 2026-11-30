import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock118000_118800 : batchVector 118000 118800 = #v[324, 5099075338, 603739663454016, 307478985957837, 448583740743357, 227671887915779, 500423581501137, 254834523827393, 367366938867173, 190114283501781] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock118800_119600 : batchVector 118800 119600 = #v[324, 5024801135, 598997443948287, 304063588975245, 449541355374227, 229375657732278, 501085050149812, 254584781369931, 380862361653265, 192227841809791] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

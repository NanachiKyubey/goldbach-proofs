import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock165600_166400 : batchVector 165600 166400 = #v[324, 3661003698, 607730863434250, 303241477874588, 448395697210112, 228306125783905, 511712469594081, 252857409836190, 376415089179042, 187942110783913] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock166400_167200 : batchVector 166400 167200 = #v[326, 3647637376, 608445007115528, 306299857812000, 459654901841575, 225196587029910, 513982991346407, 254500239515391, 388692980060920, 189136087112010] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock215200_216000 : batchVector 215200 216000 = #v[327, 2812711607, 606410514970485, 308320260286938, 459255936497977, 231363047166292, 504168883055194, 252232371199431, 379679653373154, 190933680930686] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock216000_216800 : batchVector 216000 216800 = #v[324, 2843996220, 615453869147678, 298886704254100, 455384700432798, 222286096288805, 518474306454608, 252025356115202, 385901667053714, 188178038053353] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

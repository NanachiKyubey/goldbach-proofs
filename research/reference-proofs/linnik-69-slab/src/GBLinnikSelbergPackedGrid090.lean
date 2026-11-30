import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock160800_161600 : batchVector 160800 161600 = #v[321, 3686858340, 594301924958232, 299691984784450, 444590909635528, 226889442216265, 499746871191618, 248912856827048, 370541317263978, 188802413271937] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock161600_162400 : batchVector 161600 162400 = #v[328, 3827186240, 620002672373393, 306606700749974, 459698946793022, 225634009973467, 509644980801753, 257229077465984, 379146770177122, 191150252532918] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

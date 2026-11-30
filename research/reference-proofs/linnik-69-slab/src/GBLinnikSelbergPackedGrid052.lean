import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock100400_101200 : batchVector 100400 101200 = #v[325, 5982622201, 603062981254794, 303401943294063, 462594084807246, 228374199576640, 507144621271855, 256630296719279, 376510930388427, 191437758565976] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock101200_102000 : batchVector 101200 102000 = #v[328, 6094429444, 619229179822782, 307103159206906, 457819581764695, 229407748478873, 517187595609613, 251631670448624, 384992108115396, 189121414628023] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

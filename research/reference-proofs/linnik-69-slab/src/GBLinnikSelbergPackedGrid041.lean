import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock83200_84000 : batchVector 83200 84000 = #v[325, 7270005440, 607785563453319, 304855558726022, 444641948926097, 228810861571701, 506352516924573, 254419700712456, 378742039003676, 190051445469938] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock84000_84800 : batchVector 84000 84800 = #v[326, 7239331232, 611019228342604, 305092961047759, 458054891985289, 229852679005668, 502924875716308, 254210281325142, 371184316299677, 191397219103234] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

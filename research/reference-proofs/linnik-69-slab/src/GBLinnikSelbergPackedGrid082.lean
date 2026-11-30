import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock148000_148800 : batchVector 148000 148800 = #v[327, 4128604613, 612705123942425, 310329192956398, 447393646236261, 233622120179505, 503237724609480, 253847055416627, 368983213091939, 191640373032321] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock148800_149600 : batchVector 148800 149600 = #v[319, 3976122105, 593257219856137, 296638589824811, 456085786686176, 223154354973918, 491637362358911, 247707270384068, 375813608560347, 188560862687823] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

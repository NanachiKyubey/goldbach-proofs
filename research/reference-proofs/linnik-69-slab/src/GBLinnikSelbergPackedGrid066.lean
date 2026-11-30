import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock122800_123600 : batchVector 122800 123600 = #v[325, 5002603239, 616329093290546, 298389746211932, 459453915162668, 225368894184509, 511437503022465, 249217891505122, 382409535534327, 188313755551015] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock123600_124400 : batchVector 123600 124400 = #v[328, 4893489151, 606802606194883, 311102697886485, 458386944502085, 232598727491094, 500600273565503, 256534219998743, 374646888374251, 193480651635008] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock152800_153600 : batchVector 152800 153600 = #v[326, 3993344708, 611789668556637, 303588526328646, 461596992910712, 227578359405237, 503448781141733, 254075495534897, 383760484460400, 193744773120405] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock153600_154400 : batchVector 153600 154400 = #v[325, 3929022685, 605069330120347, 303427103563434, 453050987184230, 226735573609123, 502956107405294, 251008874529016, 374296188319338, 189253983003080] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

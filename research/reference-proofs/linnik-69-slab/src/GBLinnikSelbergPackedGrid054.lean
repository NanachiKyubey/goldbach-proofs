import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock103600_104400 : batchVector 103600 104400 = #v[325, 5868731418, 610329761819400, 303770195835002, 451738475331098, 225474646895598, 513364786863955, 252226506029466, 382487953984151, 186590604579213] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock104400_105200 : batchVector 104400 105200 = #v[328, 5806204791, 608475044081959, 306525109339438, 460400048912286, 232113557273803, 509945005849986, 254731732540080, 381273243440005, 192709342882378] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

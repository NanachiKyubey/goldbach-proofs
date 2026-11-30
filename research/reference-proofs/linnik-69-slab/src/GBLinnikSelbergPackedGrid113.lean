import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock197600_198400 : batchVector 197600 198400 = #v[325, 3028119947, 599571788585661, 304549297507368, 460264242437778, 229509252130201, 505288651140610, 251825158731297, 384659319616095, 188455908793608] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock198400_199200 : batchVector 198400 199200 = #v[324, 3043485107, 605054915646595, 303383421801969, 452416078375121, 230364811363412, 504717920268740, 251400077403544, 372664503840186, 191230476352617] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

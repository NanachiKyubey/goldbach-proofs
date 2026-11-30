import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock121200_122000 : batchVector 121200 122000 = #v[322, 4977917962, 605273568834203, 296288998474226, 456523168979787, 226270617343303, 500962901436988, 249336754561377, 378358039790712, 188912272928808] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock122000_122800 : batchVector 122000 122800 = #v[324, 4896537872, 599321556663513, 308043684328362, 446560291633147, 227534166683571, 508396869207987, 254849007563634, 375504386398958, 187196213569981] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

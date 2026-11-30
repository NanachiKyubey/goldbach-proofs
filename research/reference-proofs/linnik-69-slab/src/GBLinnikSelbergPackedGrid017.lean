import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock44800_45600 : batchVector 44800 45600 = #v[326, 13443929834, 607734731402645, 305570998367937, 459393438767086, 229174623732428, 501260189966954, 254005795211529, 378668766108396, 189294172721778] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock45600_46400 : batchVector 45600 46400 = #v[323, 13043906476, 599967748671003, 304152116487699, 440710370718418, 230101519218249, 501803102057667, 253189183354829, 370307250276161, 191299448192204] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

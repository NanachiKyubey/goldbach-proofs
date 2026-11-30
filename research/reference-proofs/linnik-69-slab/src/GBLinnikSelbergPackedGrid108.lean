import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock189600_190400 : batchVector 189600 190400 = #v[325, 3226512924, 613024733651214, 306708480774860, 453109670871794, 226889046454092, 503079648602319, 253759070226925, 371507802632193, 186881616619150] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock190400_191200 : batchVector 190400 191200 = #v[326, 3260688691, 622135267734038, 304031518899759, 461233298388098, 223437449996372, 508765975974496, 251416540027130, 378546788017195, 185555007202136] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

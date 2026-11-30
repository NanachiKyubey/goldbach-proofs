import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock90800_91600 : batchVector 90800 91600 = #v[326, 6702928703, 611306035722550, 303292506830217, 460404710139683, 229220715269986, 508792019372931, 252790798663611, 385114065042371, 188637327850636] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock91600_92400 : batchVector 91600 92400 = #v[325, 6626093361, 609604508033460, 302284904680183, 462437965330745, 227304329581148, 502858472182543, 252504773894081, 375322342944452, 190138612259670] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

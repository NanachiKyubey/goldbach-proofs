import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock48000_48800 : batchVector 48000 48800 = #v[321, 12302023620, 595459753075697, 297903013221886, 449862617920337, 224033360141322, 501825272339952, 253851352432104, 380453866157796, 190146558471861] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock48800_49600 : batchVector 48800 49600 = #v[325, 12295047079, 604847002544641, 307826378188193, 453002262046454, 224147574462803, 505149165725792, 255249500244768, 376066381299869, 187302545064760] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

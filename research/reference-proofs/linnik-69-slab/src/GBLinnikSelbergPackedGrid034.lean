import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock72000_72800 : batchVector 72000 72800 = #v[324, 8420104774, 609634901648670, 306158984543098, 443661578151320, 228040130241787, 506811403198081, 254388271018155, 368933138109332, 188747007872016] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock72800_73600 : batchVector 72800 73600 = #v[321, 8109573775, 593620326826386, 302441723134190, 448448327989898, 223745467896372, 498565985449683, 251936247322531, 376294041254212, 187799875785559] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock68800_69600 : batchVector 68800 69600 = #v[323, 8785033594, 607929748538614, 301160956788047, 449752344186886, 227083827628230, 501494314107811, 250916016587504, 367250618321305, 186730042703135] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock69600_70400 : batchVector 69600 70400 = #v[323, 8632259686, 604235343967151, 300866749272120, 457724661762429, 224618348114012, 502518488005050, 251499972680785, 378804431434881, 189813629255995] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

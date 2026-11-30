import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock95600_96400 : batchVector 95600 96400 = #v[323, 6254447333, 600377989698043, 304790838050015, 456764417907518, 226376408998220, 493248614861015, 254265195488545, 377734779567582, 188168297552809] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock96400_97200 : batchVector 96400 97200 = #v[323, 6324019925, 612130631294217, 300140385061792, 452062155244400, 226567695667248, 506594256447550, 245931960039129, 377349792261423, 187655498863663] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock81600_82400 : batchVector 81600 82400 = #v[323, 7384904093, 605536092257758, 300358760557431, 452527315995542, 228028288159227, 502847900633301, 249208658832242, 381332427148466, 191343210490045] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock82400_83200 : batchVector 82400 83200 = #v[325, 7316041115, 605750722775109, 304962668205962, 457021082581829, 226228313012066, 510285794303670, 256854610143204, 380869114994747, 190415381438760] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid

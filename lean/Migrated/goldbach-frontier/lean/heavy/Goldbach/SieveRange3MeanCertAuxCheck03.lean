import Goldbach.SieveRange3MeanCertAuxFinite

namespace Goldbach.SieveRange3MeanCert

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem grid_8001 : (List.range' 8001 512).all gridStep = true := by
  decide +kernel

theorem grid_8513 : (List.range' 8513 512).all gridStep = true := by
  decide +kernel

theorem grid_9025 : (List.range' 9025 512).all gridStep = true := by
  decide +kernel

theorem moments_2_211 : rangeSums 2 211 17 = (77905191280, 4158279) := by
  decide +kernel

theorem moments_2_228 : rangeSums 2 228 30 = (104979138876, 5390292) := by
  decide +kernel

theorem moments_2_258 : rangeSums 2 258 16 = (17632229426, 903249) := by
  decide +kernel

theorem moments_3_141 : rangeSums 3 141 1 = (-3459543155, 280889) := by
  decide +kernel

theorem moments_3_142 : rangeSums 3 142 1 = (-3255269240, 263661) := by
  decide +kernel

theorem moments_3_143 : rangeSums 3 143 1 = (-3062733841, 247379) := by
  decide +kernel

end Goldbach.SieveRange3MeanCert

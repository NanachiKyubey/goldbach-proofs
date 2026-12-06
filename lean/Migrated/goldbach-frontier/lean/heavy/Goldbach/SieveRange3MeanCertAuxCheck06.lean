import Goldbach.SieveRange3MeanCertAuxFinite

namespace Goldbach.SieveRange3MeanCert

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem grid_13121 : (List.range' 13121 512).all gridStep = true := by
  decide +kernel

theorem grid_13633 : (List.range' 13633 512).all gridStep = true := by
  decide +kernel

theorem grid_14145 : (List.range' 14145 512).all gridStep = true := by
  decide +kernel

theorem grid_14657 : (List.range' 14657 512).all gridStep = true := by
  decide +kernel

theorem grid_15169 : (List.range' 15169 192).all gridStep = true := by
  decide +kernel

theorem moments_3_155 : rangeSums 3 155 2 = (-2341114630, 185824) := by
  decide +kernel

theorem moments_3_157 : rangeSums 3 157 2 = (-1929621438, 152896) := by
  decide +kernel

theorem moments_3_159 : rangeSums 3 159 3 = (-2162900811, 171655) := by
  decide +kernel

theorem moments_3_162 : rangeSums 3 162 5 = (-2169535408, 171533) := by
  decide +kernel

theorem moments_3_167 : rangeSums 3 167 16 = (-1221593325, 96564) := by
  decide +kernel

end Goldbach.SieveRange3MeanCert

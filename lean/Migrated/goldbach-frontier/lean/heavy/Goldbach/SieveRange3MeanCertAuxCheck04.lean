import Goldbach.SieveRange3MeanCertAuxFinite

namespace Goldbach.SieveRange3MeanCert

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem grid_9537 : (List.range' 9537 512).all gridStep = true := by
  decide +kernel

theorem grid_10049 : (List.range' 10049 512).all gridStep = true := by
  decide +kernel

theorem grid_10561 : (List.range' 10561 512).all gridStep = true := by
  decide +kernel

theorem moments_3_144 : rangeSums 3 144 1 = (-2880536261, 232016) := by
  decide +kernel

theorem moments_3_145 : rangeSums 3 145 1 = (-2707449559, 217455) := by
  decide +kernel

theorem moments_3_146 : rangeSums 3 146 1 = (-2542191908, 203589) := by
  decide +kernel

theorem moments_3_147 : rangeSums 3 147 1 = (-2383589344, 190400) := by
  decide +kernel

theorem moments_3_148 : rangeSums 3 148 1 = (-2213373053, 176603) := by
  decide +kernel

end Goldbach.SieveRange3MeanCert

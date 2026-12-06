import Goldbach.SieveRange3MeanCertAuxFinite

namespace Goldbach.SieveRange3MeanCert

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem grid_11073 : (List.range' 11073 512).all gridStep = true := by
  decide +kernel

theorem grid_11585 : (List.range' 11585 512).all gridStep = true := by
  decide +kernel

theorem grid_12097 : (List.range' 12097 512).all gridStep = true := by
  decide +kernel

theorem grid_12609 : (List.range' 12609 512).all gridStep = true := by
  decide +kernel

theorem moments_3_149 : rangeSums 3 149 1 = (-2038374481, 162685) := by
  decide +kernel

theorem moments_3_150 : rangeSums 3 150 1 = (-1877530165, 149832) := by
  decide +kernel

theorem moments_3_151 : rangeSums 3 151 1 = (-1728875581, 137838) := by
  decide +kernel

theorem moments_3_152 : rangeSums 3 152 1 = (-1590684306, 126695) := by
  decide +kernel

theorem moments_3_153 : rangeSums 3 153 2 = (-2800894936, 222753) := by
  decide +kernel

end Goldbach.SieveRange3MeanCert

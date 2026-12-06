import Goldbach.SieveRange3MeanCertAuxFinite

namespace Goldbach.SieveRange3MeanCert

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem grid_4417 : (List.range' 4417 512).all gridStep = true := by
  decide +kernel

theorem grid_4929 : (List.range' 4929 512).all gridStep = true := by
  decide +kernel

theorem grid_5441 : (List.range' 5441 512).all gridStep = true := by
  decide +kernel

theorem grid_5953 : (List.range' 5953 512).all gridStep = true := by
  decide +kernel

theorem moments_3_138 : rangeSums 3 138 1 = (-4160472644, 339630) := by
  decide +kernel

theorem moments_3_139 : rangeSums 3 139 1 = (-3910007983, 318800) := by
  decide +kernel

theorem moments_3_140 : rangeSums 3 140 1 = (-3677157600, 299234) := by
  decide +kernel

end Goldbach.SieveRange3MeanCert

import Goldbach.SieveRange3MeanCertAuxFinite

namespace Goldbach.SieveRange3MeanCert

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem grid_6465 : (List.range' 6465 512).all gridStep = true := by
  decide +kernel

theorem grid_6977 : (List.range' 6977 512).all gridStep = true := by
  decide +kernel

theorem grid_7489 : (List.range' 7489 512).all gridStep = true := by
  decide +kernel

theorem moments_1_138 : rangeSums 1 138 411 = (-4802270900643, 126566692) := by
  decide +kernel

theorem moments_2_138 : rangeSums 2 138 7 = (152874663479, 8534247) := by
  decide +kernel

theorem moments_2_145 : rangeSums 2 145 7 = (130327729539, 7357254) := by
  decide +kernel

theorem moments_2_152 : rangeSums 2 152 8 = (122176725407, 6984603) := by
  decide +kernel

theorem moments_2_160 : rangeSums 2 160 8 = (98021208234, 5618063) := by
  decide +kernel

theorem moments_2_168 : rangeSums 2 168 9 = (83772614518, 4889385) := by
  decide +kernel

theorem moments_2_177 : rangeSums 2 177 10 = (63393453194, 3995042) := by
  decide +kernel

theorem moments_2_187 : rangeSums 2 187 11 = (47962066973, 3497844) := by
  decide +kernel

theorem moments_2_198 : rangeSums 2 198 13 = (52517317851, 3743146) := by
  decide +kernel

end Goldbach.SieveRange3MeanCert

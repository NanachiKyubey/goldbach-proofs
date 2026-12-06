import Goldbach.DoubleSieve4MeanDataCompute
import Goldbach.DoubleSieve4MeanDataGrid
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Mean

open Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk24 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [93] 93 131 =
      505719562093858981226953732 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [93] 93 131 =
      6549014826268953226032069304 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [93] 93 131 =
      1557360188191047747273366605 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [93] 93 131 =
      0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk25 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [93] 131 135 =
      0 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [93] 131 135 =
      41487603687109689036406799 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [93] 131 135 =
      6331657871031586416966602 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [93] 131 135 =
      0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk26 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [94] 94 133 =
      406288863183217928456544325 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [94] 94 133 =
      6202630933180125990144585658 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [94] 94 133 =
      1438184008831310108147524793 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [94] 94 133 =
      0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk27 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [94] 133 134 =
      0 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [94] 133 134 =
      2251950249525014745306899 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [94] 133 134 =
      316630064146303572243630 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [94] 133 134 =
      0 := by
  decide +kernel

end Goldbach.DS4Mean

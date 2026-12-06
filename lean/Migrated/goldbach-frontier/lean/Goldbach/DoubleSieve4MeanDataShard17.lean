import Goldbach.DoubleSieve4MeanDataCompute
import Goldbach.DoubleSieve4MeanDataGrid
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Mean

open Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk68 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [85] 87 88 =
      3398416217705568180546951 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [85] 87 88 =
      251784456693855241894 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [85] 87 88 =
      0 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [85] 87 88 =
      5698630203047981118305367 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk69 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [85] 88 89 =
      2464037300265264907608270 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [85] 88 89 =
      188673236656128827275 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [85] 88 89 =
      0 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [85] 88 89 =
      3849925817077851888415488 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk70 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [85] 89 93 =
      3528643151899947232267308 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [85] 89 93 =
      7723976228581486413147 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [85] 89 93 =
      0 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [85] 89 93 =
      2620203647926996098546755 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk71 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [86] 86 87 =
      2051455896803942472419014 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [86] 86 87 =
      32537728797429857577274 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [86] 86 87 =
      0 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [86] 86 87 =
      3424433899005527861948627 := by
  decide +kernel

end Goldbach.DS4Mean

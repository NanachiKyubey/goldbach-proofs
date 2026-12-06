import Goldbach.DoubleSieve4MeanDataCompute
import Goldbach.DoubleSieve4MeanDataGrid
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Mean

open Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk52 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [83] 88 89 =
      2617890812151251266768365 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [83] 88 89 =
      1106154549928196038537 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [83] 88 89 =
      0 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [83] 88 89 =
      4550907509336045623543171 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk53 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [83] 89 90 =
      3283393426581487737115649 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [83] 89 90 =
      0 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [83] 89 90 =
      0 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [83] 89 90 =
      2791028592939017105839797 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk54 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [83] 90 93 =
      2760918032047396400442054 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [83] 90 93 =
      1935525000612397141518 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [83] 90 93 =
      0 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [83] 90 93 =
      1551279564477667559492735 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk55 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [84, 84] 84 93 =
      2020396552334226804901533 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [84, 84] 84 93 =
      415997267876157407200184 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [84, 84] 84 93 =
      0 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [84, 84] 84 93 =
      4516678669233647557303615 := by
  decide +kernel

end Goldbach.DS4Mean

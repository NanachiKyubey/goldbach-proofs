import Goldbach.DoubleSieve4MeanDataCompute
import Goldbach.DoubleSieve4MeanDataGrid
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Mean

open Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk44 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [83, 83] 92 98 =
      657235054526865124491497 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [83, 83] 92 98 =
      922922824161356180372 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [83, 83] 92 98 =
      0 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [83, 83] 92 98 =
      1014716451803620595958722 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk45 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [83, 84] 84 93 =
      4195972632776212979789607 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [83, 84] 84 93 =
      879395936370902943556054 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [83, 84] 84 93 =
      0 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [83, 84] 84 93 =
      9228877307580150183751717 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk46 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [83, 84] 93 98 =
      786901134614369594053142 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [83, 84] 93 98 =
      1842036136390199629526 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [83, 84] 93 98 =
      0 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [83, 84] 93 98 =
      939944691304930001510262 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk47 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [83, 85] 85 94 =
      3932187990891079383636867 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [83, 85] 85 94 =
      547254769221827468570343 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [83, 85] 85 94 =
      0 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [83, 85] 85 94 =
      8290724023044187408263997 := by
  decide +kernel

end Goldbach.DS4Mean

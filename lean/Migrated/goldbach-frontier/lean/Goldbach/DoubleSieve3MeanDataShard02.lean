import Goldbach.DoubleSieve3MeanDataCompute
import Goldbach.DoubleSieve3MeanDataGrid
import Goldbach.DoubleSieve3SignDataWords

set_option Elab.async false

namespace Goldbach.DS3Mean

open Goldbach.DS3Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk08 :
    mSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [70] 106 113 =
      0 ∧
    mSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [70] 106 113 =
      343757768660966054722716333 ∧
    mSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [70] 106 113 =
      55947335884745873356234038 ∧
    mSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [70] 106 113 =
      0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk09 :
    mSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [71] 71 109 =
      1475660052419900025126361332 ∧
    mSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [71] 71 109 =
      12224066972339727889557271175 ∧
    mSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [71] 71 109 =
      3097025457463580194398725321 ∧
    mSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [71] 71 109 =
      0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk10 :
    mSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [71] 109 113 =
      0 ∧
    mSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [71] 109 113 =
      77692661980020156097435206 ∧
    mSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [71] 109 113 =
      11468160810820562503341657 ∧
    mSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [71] 109 113 =
      0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk11 :
    mSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [72] 72 111 =
      1305650142602892530543854736 ∧
    mSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [72] 72 111 =
      11271758753640629754593707942 ∧
    mSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [72] 72 111 =
      2794272592190981282425942971 ∧
    mSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [72] 72 111 =
      78996213308235071048546 := by
  decide +kernel

end Goldbach.DS3Mean

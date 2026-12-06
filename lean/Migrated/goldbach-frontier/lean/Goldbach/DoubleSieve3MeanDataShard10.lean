import Goldbach.DoubleSieve3MeanDataCompute
import Goldbach.DoubleSieve3MeanDataGrid
import Goldbach.DoubleSieve3SignDataWords

set_option Elab.async false

namespace Goldbach.DS3Mean

open Goldbach.DS3Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk40 :
    mSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [69] 72 74 =
      8691528441703875203764821 ∧
    mSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [69] 72 74 =
      0 ∧
    mSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [69] 72 74 =
      0 ∧
    mSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [69] 72 74 =
      7911353018905499089387277 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk41 :
    mSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [69] 74 76 =
      815285107142585100769552 ∧
    mSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [69] 74 76 =
      0 ∧
    mSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [69] 74 76 =
      0 ∧
    mSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [69] 74 76 =
      380475511506705119157266 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk42 :
    mSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [70] 70 71 =
      5158042270865505756168294 ∧
    mSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [70] 70 71 =
      295484089470962889535164 ∧
    mSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [70] 70 71 =
      0 ∧
    mSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [70] 70 71 =
      4898465620529147353181914 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk43 :
    mSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [70] 71 72 =
      7974871516665590428999078 ∧
    mSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [70] 71 72 =
      0 ∧
    mSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [70] 71 72 =
      0 ∧
    mSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [70] 71 72 =
      7823902826519062998098947 := by
  decide +kernel

end Goldbach.DS3Mean

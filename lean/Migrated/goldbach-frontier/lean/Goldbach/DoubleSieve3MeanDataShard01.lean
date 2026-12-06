import Goldbach.DoubleSieve3MeanDataCompute
import Goldbach.DoubleSieve3MeanDataGrid
import Goldbach.DoubleSieve3SignDataWords

set_option Elab.async false

namespace Goldbach.DS3Mean

open Goldbach.DS3Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk04 :
    mSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [68] 102 114 =
      0 ∧
    mSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [68] 102 114 =
      1085038599965176082776722723 ∧
    mSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [68] 102 114 =
      201769764068672311949123724 ∧
    mSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [68] 102 114 =
      0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk05 :
    mSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [69] 69 104 =
      1821859409803879182154253656 ∧
    mSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [69] 69 104 =
      13590281064034500816656675687 ∧
    mSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [69] 69 104 =
      3769916608912695873223648043 ∧
    mSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [69] 69 104 =
      0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk06 :
    mSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [69] 104 114 =
      0 ∧
    mSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [69] 104 114 =
      659362829228845253079379510 ∧
    mSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [69] 104 114 =
      113962995157502471737224394 ∧
    mSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [69] 104 114 =
      0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk07 :
    mSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [70] 70 106 =
      1647649416815098775927484177 ∧
    mSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [70] 70 106 =
      12826805158823714180385517143 ∧
    mSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [70] 70 106 =
      3393576391186281896123659144 ∧
    mSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [70] 70 106 =
      0 := by
  decide +kernel

end Goldbach.DS3Mean

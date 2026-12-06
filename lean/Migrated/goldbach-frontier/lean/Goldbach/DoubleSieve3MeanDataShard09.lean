import Goldbach.DoubleSieve3MeanDataCompute
import Goldbach.DoubleSieve3MeanDataGrid
import Goldbach.DoubleSieve3SignDataWords

set_option Elab.async false

namespace Goldbach.DS3Mean

open Goldbach.DS3Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk36 :
    mSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [69, 69] 69 78 =
      6334042122704866490176547 ∧
    mSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [69, 69] 69 78 =
      892132721373010304447266 ∧
    mSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [69, 69] 69 78 =
      83115537241368561097 ∧
    mSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [69, 69] 69 78 =
      6748118076708881735585657 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk37 :
    mSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [69, 69] 78 79 =
      43436122035875408288840 ∧
    mSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [69, 69] 78 79 =
      0 ∧
    mSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [69, 69] 78 79 =
      0 ∧
    mSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [69, 69] 78 79 =
      10997512758407916508602 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk38 :
    mSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [69] 70 71 =
      11099127723474154123281017 ∧
    mSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [69] 70 71 =
      760269847777308407575380 ∧
    mSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [69] 70 71 =
      0 ∧
    mSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [69] 70 71 =
      10619561449172317227676576 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk39 :
    mSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [69] 71 72 =
      8780634425075837599460763 ∧
    mSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [69] 71 72 =
      0 ∧
    mSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [69] 71 72 =
      0 ∧
    mSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [69] 71 72 =
      7975550246251090828464293 := by
  decide +kernel

end Goldbach.DS3Mean

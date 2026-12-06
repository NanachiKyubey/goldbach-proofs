import Goldbach.DoubleSieve3MeanDataCompute
import Goldbach.DoubleSieve3MeanDataGrid
import Goldbach.DoubleSieve3SignDataWords

set_option Elab.async false

namespace Goldbach.DS3Mean

open Goldbach.DS3Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk16 :
    mSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 76 77 =
      641566504081419296696729094 ∧
    mSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 76 77 =
      8022979382884215115665709338 ∧
    mSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 76 77 =
      1902067379720806866191414317 ∧
    mSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 76 77 =
      0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk17 :
    mSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 77 78 =
      492345438142157368848020952 ∧
    mSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 77 78 =
      7447691236320588033983530575 ∧
    mSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 77 78 =
      1716421913821408153220384943 ∧
    mSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 77 78 =
      0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk18 :
    mSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 78 79 =
      364686012848173119058492060 ∧
    mSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 78 79 =
      6880236189955465117568817037 ∧
    mSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 78 79 =
      1528589140910146510980425454 ∧
    mSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 78 79 =
      0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk19 :
    mSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 79 80 =
      257629348076994864286650026 ∧
    mSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 79 80 =
      6319970632759351561435665327 ∧
    mSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 79 80 =
      1356486232159003188920193938 ∧
    mSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 79 80 =
      0 := by
  decide +kernel

end Goldbach.DS3Mean

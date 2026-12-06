import Goldbach.DoubleSieve4MeanDataCompute
import Goldbach.DoubleSieve4MeanDataGrid
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Mean

open Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk04 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [83] 83 112 =
      1612359715687215215272847166 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [83] 83 112 =
      9269123006627858952491938978 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [83] 83 112 =
      3049980098646195521067472070 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [83] 83 112 =
      0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk05 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [83] 112 140 =
      6085324785932936898951518 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [83] 112 140 =
      3421843898674744318091822612 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [83] 112 140 =
      660112628334967704733954617 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [83] 112 140 =
      0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk06 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [84] 84 114 =
      1503062761654457085024258738 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [84] 84 114 =
      9148200781860155882350471653 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [84] 84 114 =
      2821133032389567414770204033 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [84] 84 114 =
      0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk07 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [84] 114 139 =
      0 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [84] 114 139 =
      2798960503984415420362301636 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [84] 114 139 =
      512386759928190695192394824 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [84] 114 139 =
      0 := by
  decide +kernel

end Goldbach.DS4Mean

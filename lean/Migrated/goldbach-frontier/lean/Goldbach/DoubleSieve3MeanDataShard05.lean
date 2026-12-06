import Goldbach.DoubleSieve3MeanDataCompute
import Goldbach.DoubleSieve3MeanDataGrid
import Goldbach.DoubleSieve3SignDataWords

set_option Elab.async false

namespace Goldbach.DS3Mean

open Goldbach.DS3Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk20 :
    mSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 80 81 =
      170284850347570971290565721 ∧
    mSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 80 81 =
      5766269169794144378820782264 ∧
    mSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 80 81 =
      1198909303086004136875979339 ∧
    mSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 80 81 =
      0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk21 :
    mSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 81 82 =
      101825776489203811478087758 ∧
    mSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 81 82 =
      5218522328250523024548097639 ∧
    mSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 81 82 =
      1054361493806116479828064064 ∧
    mSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 81 82 =
      0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk22 :
    mSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 82 83 =
      51485198296868739278222622 ∧
    mSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 82 83 =
      4676134335761738434860172128 ∧
    mSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 82 83 =
      921253441162520463716265869 ∧
    mSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 82 83 =
      0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk23 :
    mSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 83 85 =
      20921562532937888398339510 ∧
    mSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 83 85 =
      7743628296927903944983483371 ∧
    mSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 83 85 =
      1484705871078769683226637453 ∧
    mSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 83 85 =
      0 := by
  decide +kernel

end Goldbach.DS3Mean

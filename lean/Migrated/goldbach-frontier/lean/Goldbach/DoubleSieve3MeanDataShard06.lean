import Goldbach.DoubleSieve3MeanDataCompute
import Goldbach.DoubleSieve3MeanDataGrid
import Goldbach.DoubleSieve3SignDataWords

set_option Elab.async false

namespace Goldbach.DS3Mean

open Goldbach.DS3Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk24 :
    mSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 85 87 =
      0 ∧
    mSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 85 87 =
      5675768539294445934829824409 ∧
    mSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 85 87 =
      1069381408033925984275157529 ∧
    mSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 85 87 =
      0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk25 :
    mSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 87 90 =
      0 ∧
    mSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 87 90 =
      5340697732584226851154403502 ∧
    mSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 87 90 =
      978820667730739196171372628 ∧
    mSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 87 90 =
      0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk26 :
    mSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 90 95 =
      0 ∧
    mSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 90 95 =
      3284075857308390535305686680 ∧
    mSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 90 95 =
      559844348040113731318308124 ∧
    mSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 90 95 =
      0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk27 :
    mSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 95 99 =
      0 ∧
    mSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 95 99 =
      256874813120736269833365069 ∧
    mSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 95 99 =
      39009719077654647819855112 ∧
    mSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 95 99 =
      0 := by
  decide +kernel

end Goldbach.DS3Mean

import Goldbach.DoubleSieve3MeanDataCompute
import Goldbach.DoubleSieve3MeanDataGrid
import Goldbach.DoubleSieve3SignDataWords

set_option Elab.async false

namespace Goldbach.DS3Mean

open Goldbach.DS3Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk12 :
    mSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [72] 111 112 =
      0 ∧
    mSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [72] 111 112 =
      4199798727716750604279440 ∧
    mSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [72] 111 112 =
      566326413175775703303149 ∧
    mSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [72] 111 112 =
      0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk13 :
    mSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 73 74 =
      1137384331613371515098196115 ∧
    mSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 73 74 =
      10312295066745678172398408958 ∧
    mSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 73 74 =
      2527189941322618267543364802 ∧
    mSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 73 74 =
      461509582890870524644748 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk14 :
    mSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 74 75 =
      970631896219635194553764574 ∧
    mSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 74 75 =
      9429352711772918808131357730 ∧
    mSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 74 75 =
      2299659179800856020620008823 ∧
    mSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 74 75 =
      0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk15 :
    mSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 75 76 =
      805165695347740420445441403 ∧
    mSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 75 76 =
      8656059848693962047442383012 ∧
    mSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 75 76 =
      2093877886971255605898205114 ∧
    mSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 75 76 =
      1657387460199250156063145 := by
  decide +kernel

end Goldbach.DS3Mean

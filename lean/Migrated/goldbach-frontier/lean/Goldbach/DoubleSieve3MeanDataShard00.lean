import Goldbach.DoubleSieve3MeanDataCompute
import Goldbach.DoubleSieve3MeanDataGrid
import Goldbach.DoubleSieve3SignDataWords

set_option Elab.async false

namespace Goldbach.DS3Mean

open Goldbach.DS3Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk00 :
    mSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 0 [] 68 296 =
      341577269641323759718145077892 ∧
    mSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 0 [] 68 296 =
      5878764291357159900252817796250 ∧
    mSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 0 [] 68 296 =
      3087247611372672705508901051359 ∧
    mSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 0 [] 68 296 =
      0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk01 :
    mSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [] 68 105 =
      1345393885509929368544737071987 ∧
    mSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [] 68 105 =
      0 ∧
    mSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [] 68 105 =
      0 ∧
    mSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [] 68 105 =
      737465201041699967848052772839 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk02 :
    mSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [] 105 148 =
      244922579506662769109007722852 ∧
    mSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [] 105 148 =
      0 ∧
    mSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [] 105 148 =
      0 ∧
    mSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [] 105 148 =
      106715195078460659047461328336 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk03 :
    mSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [68] 68 102 =
      1998386558465390574679546198 ∧
    mSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [68] 68 102 =
      14279157184793061679485727743 ∧
    mSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [68] 68 102 =
      4228624994248438015200624225 ∧
    mSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [68] 68 102 =
      0 := by
  decide +kernel

end Goldbach.DS3Mean

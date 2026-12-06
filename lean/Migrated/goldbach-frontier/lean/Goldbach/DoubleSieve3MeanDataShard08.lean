import Goldbach.DoubleSieve3MeanDataCompute
import Goldbach.DoubleSieve3MeanDataGrid
import Goldbach.DoubleSieve3SignDataWords

set_option Elab.async false

namespace Goldbach.DS3Mean

open Goldbach.DS3Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk32 :
    mSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [68] 70 71 =
      11359109834573586478257519 ∧
    mSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [68] 70 71 =
      683532209447309410595954 ∧
    mSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [68] 70 71 =
      62310236694298714932 ∧
    mSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [68] 70 71 =
      11283299298809475277795385 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk33 :
    mSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [68] 71 72 =
      9272274426961969154666508 ∧
    mSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [68] 71 72 =
      477343740768111863703 ∧
    mSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [68] 71 72 =
      0 ∧
    mSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [68] 71 72 =
      8214849635155454604851536 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk34 :
    mSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [68] 72 73 =
      6628125044266651394159344 ∧
    mSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [68] 72 73 =
      0 ∧
    mSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [68] 72 73 =
      0 ∧
    mSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [68] 72 73 =
      5892978559233781112205859 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk35 :
    mSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [68] 73 76 =
      5394430983776440478331551 ∧
    mSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [68] 73 76 =
      0 ∧
    mSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [68] 73 76 =
      0 ∧
    mSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [68] 73 76 =
      4009059687066106082380470 := by
  decide +kernel

end Goldbach.DS3Mean

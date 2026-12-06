import Goldbach.DoubleSieve3MeanDataCompute
import Goldbach.DoubleSieve3MeanDataGrid
import Goldbach.DoubleSieve3SignDataWords

set_option Elab.async false

namespace Goldbach.DS3Mean

open Goldbach.DS3Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk28 :
    mSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [68, 68] 68 77 =
      6793957982931632494704745 ∧
    mSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [68, 68] 68 77 =
      1369483291431562290342348 ∧
    mSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [68, 68] 68 77 =
      271328456847994421621 ∧
    mSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [68, 68] 68 77 =
      8596261109452286704287015 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk29 :
    mSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [68, 68] 77 80 =
      619651465214352746925397 ∧
    mSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [68, 68] 77 80 =
      0 ∧
    mSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [68, 68] 77 80 =
      0 ∧
    mSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [68, 68] 77 80 =
      413342972445851474923739 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk30 :
    mSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [68, 69] 69 78 =
      12822831717959357664552252 ∧
    mSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [68, 69] 69 78 =
      1858195501902976684023711 ∧
    mSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [68, 69] 69 78 =
      312214441338328704022 ∧
    mSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [68, 69] 69 78 =
      14702396452181595246963723 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk31 :
    mSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [68, 69] 78 80 =
      340382883754581304023460 ∧
    mSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [68, 69] 78 80 =
      0 ∧
    mSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [68, 69] 78 80 =
      0 ∧
    mSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [68, 69] 78 80 =
      95598697130102127162159 := by
  decide +kernel

end Goldbach.DS3Mean

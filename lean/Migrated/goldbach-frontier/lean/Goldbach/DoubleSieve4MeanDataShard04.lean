import Goldbach.DoubleSieve4MeanDataCompute
import Goldbach.DoubleSieve4MeanDataGrid
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Mean

open Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk16 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [89] 89 122 =
      939977506738674089081613876 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [89] 89 122 =
      7832537984443796373654062363 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [89] 89 122 =
      1990896796648201333375640884 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [89] 89 122 =
      0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk17 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [89] 122 137 =
      0 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [89] 122 137 =
      855908834028978824360075911 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [89] 122 137 =
      145914357501490848820929247 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [89] 122 137 =
      0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk18 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [90] 90 124 =
      830292168317358153695751305 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [90] 90 124 =
      7499495770131730354176386099 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [90] 90 124 =
      1877636767650170986613336311 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [90] 90 124 =
      0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk19 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [90] 124 136 =
      0 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [90] 124 136 =
      571908135063528677201201598 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [90] 124 136 =
      96299764587056995520244229 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [90] 124 136 =
      0 := by
  decide +kernel

end Goldbach.DS4Mean

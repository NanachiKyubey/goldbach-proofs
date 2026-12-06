import Goldbach.DoubleSieve3MeanDataCompute
import Goldbach.DoubleSieve3MeanDataGrid
import Goldbach.DoubleSieve3SignDataWords

set_option Elab.async false

namespace Goldbach.DS3Mean

open Goldbach.DS3Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk44 :
    mSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [70] 72 76 =
      7205191953254546585233695 ∧
    mSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [70] 72 76 =
      0 ∧
    mSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [70] 72 76 =
      0 ∧
    mSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [70] 72 76 =
      6509997166172309403695455 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk45 :
    mSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [71] 71 72 =
      3978266968638570306086376 ∧
    mSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [71] 71 72 =
      15239913131546725203652 ∧
    mSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [71] 71 72 =
      0 ∧
    mSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [71] 71 72 =
      3470416447453231739534892 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk46 :
    mSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [71] 72 75 =
      5901658819040602134556064 ∧
    mSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [71] 72 75 =
      46876177994739363697226 ∧
    mSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [71] 72 75 =
      0 ∧
    mSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [71] 72 75 =
      4707923455181455366943876 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk47 :
    mSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 3 [] 72 74 =
      2536538627322191353881076 ∧
    mSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 3 [] 72 74 =
      18739596731192019800291 ∧
    mSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 3 [] 72 74 =
      0 ∧
    mSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 3 [] 72 74 =
      1565332679137767977540741 := by
  decide +kernel

end Goldbach.DS3Mean

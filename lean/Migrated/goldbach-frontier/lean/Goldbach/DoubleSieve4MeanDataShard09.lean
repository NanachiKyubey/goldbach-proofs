import Goldbach.DoubleSieve4MeanDataCompute
import Goldbach.DoubleSieve4MeanDataGrid
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Mean

open Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk36 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 103 104 =
      326551255702943320608128 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 103 104 =
      2897338609764150448693089854 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 103 104 =
      547050411641514638933859515 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 103 104 =
      0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk37 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 104 105 =
      0 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 104 105 =
      2545898936275802696404424369 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 104 105 =
      477935410911852573691010443 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 104 105 =
      0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk38 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 105 107 =
      0 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 105 107 =
      4128527452878275789529255915 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 105 107 =
      768131863432686624541073533 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 105 107 =
      0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk39 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 107 109 =
      0 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 107 109 =
      3015647500208821928430203042 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 107 109 =
      549666704938141115894522374 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 107 109 =
      0 := by
  decide +kernel

end Goldbach.DS4Mean

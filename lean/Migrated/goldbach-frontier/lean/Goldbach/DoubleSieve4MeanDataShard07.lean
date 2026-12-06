import Goldbach.DoubleSieve4MeanDataCompute
import Goldbach.DoubleSieve4MeanDataGrid
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Mean

open Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk28 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 95 96 =
      318777311718037282551887421 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 95 96 =
      5823632333534619422928548055 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 95 96 =
      1309266607255224038282637284 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 95 96 =
      0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk29 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 96 97 =
      242747277698433825551419808 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 96 97 =
      5446460153728261595616933419 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 96 97 =
      1189069493771559147560741521 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 96 97 =
      0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk30 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 97 98 =
      177786828785729687580974267 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 97 98 =
      5073082737011015862601593224 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 97 98 =
      1077111911028892690873086443 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 97 98 =
      0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk31 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 98 99 =
      123508343382416226919683883 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 98 99 =
      4703222797671102914610737704 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 98 99 =
      972967902193325308556399445 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 98 99 =
      0 := by
  decide +kernel

end Goldbach.DS4Mean

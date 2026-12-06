import Goldbach.DoubleSieve4MeanDataCompute
import Goldbach.DoubleSieve4MeanDataGrid
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Mean

open Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk00 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 0 [] 83 362 =
      344166139382977584303623077683 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 0 [] 83 362 =
      5891305287497365359761138089939 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 0 [] 83 362 =
      3102681102467180186184004313618 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 0 [] 83 362 =
      0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk01 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [] 83 110 =
      1020125019115053181729356857982 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [] 83 110 =
      0 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [] 83 110 =
      0 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [] 83 110 =
      577677178610380207638426404729 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk02 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [] 110 157 =
      542330180334922613853144716078 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [] 110 157 =
      0 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [] 110 157 =
      0 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [] 110 157 =
      263466133688813752386747221805 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk03 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [] 157 181 =
      41949803425920736688300430788 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [] 157 181 =
      0 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [] 157 181 =
      0 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [] 157 181 =
      11076460490293286392348940512 := by
  decide +kernel

end Goldbach.DS4Mean

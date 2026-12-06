import Goldbach.DoubleSieve4MeanDataCompute
import Goldbach.DoubleSieve4MeanDataGrid
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Mean

open Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk20 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [91] 91 126 =
      721346404578257690323300158 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [91] 91 126 =
      7152854664643143850827479217 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [91] 91 126 =
      1770272740501549309096920126 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [91] 91 126 =
      0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk21 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [91] 126 136 =
      0 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [91] 126 136 =
      348479316096654654509601024 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [91] 126 136 =
      57841393491301138279849194 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [91] 126 136 =
      0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk22 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [92] 92 128 =
      613040993545311083558554652 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [92] 92 128 =
      6825205134588853103115923010 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [92] 92 128 =
      1663706564992684665540593129 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [92] 92 128 =
      1930216669986325834555003 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk23 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [92] 128 135 =
      0 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [92] 128 135 =
      182544255259071250295739328 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [92] 128 135 =
      29626317862864899558270370 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [92] 128 135 =
      0 := by
  decide +kernel

end Goldbach.DS4Mean

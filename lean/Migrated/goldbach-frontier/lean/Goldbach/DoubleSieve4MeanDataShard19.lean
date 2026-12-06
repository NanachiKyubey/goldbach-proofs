import Goldbach.DoubleSieve4MeanDataCompute
import Goldbach.DoubleSieve4MeanDataGrid
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Mean

open Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk76 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [87] 88 90 =
      4119973802415093188018335 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [87] 88 90 =
      71798057365765795925720 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [87] 88 90 =
      0 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [87] 88 90 =
      3841114096891219524494747 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk77 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [87] 90 92 =
      384572204925517113034187 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [87] 90 92 =
      0 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [87] 90 92 =
      0 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [87] 90 92 =
      182115529269484968873523 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk78 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 3 [] 88 89 =
      2220327732600045287544157 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 3 [] 88 89 =
      28134911692592374121609 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 3 [] 88 89 =
      0 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 3 [] 88 89 =
      1731762263202463134700285 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk79 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 3 [] 89 91 =
      330251533776615476365597 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 3 [] 89 91 =
      1057358915066902781877 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 3 [] 89 91 =
      0 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 3 [] 89 91 =
      165390399042528982703812 := by
  decide +kernel

end Goldbach.DS4Mean

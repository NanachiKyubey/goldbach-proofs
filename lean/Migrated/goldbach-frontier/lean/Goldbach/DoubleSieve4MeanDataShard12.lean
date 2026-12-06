import Goldbach.DoubleSieve4MeanDataCompute
import Goldbach.DoubleSieve4MeanDataGrid
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Mean

open Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk48 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [83, 85] 94 97 =
      301736714070681884204317 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [83, 85] 94 97 =
      919042331437125701264 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [83, 85] 94 97 =
      0 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [83, 85] 94 97 =
      319888546522653470144572 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk49 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [83, 86] 86 95 =
      3805711979822470696824814 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [83, 86] 86 95 =
      202332503683069719633328 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [83, 86] 86 95 =
      0 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [83, 86] 86 95 =
      7127242821793748946172387 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk50 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [83, 86] 95 97 =
      33280377504660476935510 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [83, 86] 95 97 =
      0 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [83, 86] 95 97 =
      0 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [83, 86] 95 97 =
      36588894216961016687726 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk51 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [83] 87 88 =
      3373869012613676948193510 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [83] 87 88 =
      1961909983913911399216 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [83] 87 88 =
      0 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [83] 87 88 =
      5881983341545713416889026 := by
  decide +kernel

end Goldbach.DS4Mean

import Goldbach.DoubleSieve4MeanDataCompute
import Goldbach.DoubleSieve4MeanDataGrid
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Mean

open Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk56 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [84, 84] 93 97 =
      295010031433970946494040 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [84, 84] 93 97 =
      919207903615767365307 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [84, 84] 93 97 =
      0 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [84, 84] 93 97 =
      346544482320862930707117 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk57 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [84, 85] 85 94 =
      4021056132516327294128139 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [84, 85] 85 94 =
      588307477800694472274326 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [84, 85] 85 94 =
      0 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [84, 85] 85 94 =
      8258864412534949364488839 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk58 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [84, 85] 94 97 =
      164842463887276318209825 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [84, 85] 94 97 =
      63162097306514870917 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [84, 85] 94 97 =
      0 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [84, 85] 94 97 =
      191040067773142779155418 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk59 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [84, 86] 86 95 =
      3904510444692089141359654 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [84, 86] 86 95 =
      190556490700367839405022 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [84, 86] 86 95 =
      0 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [84, 86] 86 95 =
      7063332153303700012047611 := by
  decide +kernel

end Goldbach.DS4Mean

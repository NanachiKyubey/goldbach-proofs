import Goldbach.DoubleSieve4MeanDataCompute
import Goldbach.DoubleSieve4MeanDataGrid
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Mean

open Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk72 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [86] 87 88 =
      3339890126740299626511842 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [86] 87 88 =
      188623032155301139256 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [86] 87 88 =
      0 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [86] 87 88 =
      5426407655270556002687254 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk73 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [86] 88 89 =
      2304698478420557624497517 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [86] 88 89 =
      125648050208586148884 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [86] 88 89 =
      0 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [86] 88 89 =
      3360973223741045218569510 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk74 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [86] 89 92 =
      2633077691284321725812244 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [86] 89 92 =
      7713733661131294438951 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [86] 89 92 =
      0 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [86] 89 92 =
      1869561351131501221834200 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk75 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [87] 87 88 =
      1977016294451616613277411 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [87] 87 88 =
      27738172562886880890918 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [87] 87 88 =
      0 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [87] 87 88 =
      2377780265880919641665311 := by
  decide +kernel

end Goldbach.DS4Mean

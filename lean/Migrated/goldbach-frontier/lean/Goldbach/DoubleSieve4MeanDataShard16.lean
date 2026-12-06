import Goldbach.DoubleSieve4MeanDataCompute
import Goldbach.DoubleSieve4MeanDataGrid
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Mean

open Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk64 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [84] 91 93 =
      466744110912140967616652 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [84] 91 93 =
      0 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [84] 91 93 =
      0 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [84] 91 93 =
      182495945996309382552925 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk65 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [85, 85] 85 94 =
      2053334448127153808808642 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [85, 85] 85 94 =
      255995185624839456313465 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [85, 85] 85 94 =
      0 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [85, 85] 85 94 =
      4021786981654563187164021 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk66 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [85, 85] 94 96 =
      53286774331929061943881 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [85, 85] 94 96 =
      31531470718309940805 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [85, 85] 94 96 =
      0 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [85, 85] 94 96 =
      48376595323033841115258 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk67 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [85] 86 87 =
      4080617778133640888669237 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [85] 86 87 =
      154387315184386469822878 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [85] 86 87 =
      0 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [85] 86 87 =
      7082877990752750709369375 := by
  decide +kernel

end Goldbach.DS4Mean

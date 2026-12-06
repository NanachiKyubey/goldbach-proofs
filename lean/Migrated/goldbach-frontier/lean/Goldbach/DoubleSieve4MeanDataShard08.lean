import Goldbach.DoubleSieve4MeanDataCompute
import Goldbach.DoubleSieve4MeanDataGrid
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Mean

open Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk32 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 99 100 =
      79547227407064706946943343 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 99 100 =
      4336608693359043608506413730 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 99 100 =
      875899768530631502998676297 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 99 100 =
      0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk33 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 100 101 =
      45560727531760129324703009 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 100 101 =
      3972973763880117289862663184 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 100 101 =
      785215566224828706271043179 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 100 101 =
      0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk34 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 101 102 =
      21226834317548420622626903 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 101 102 =
      3612055683150406386855922764 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 101 102 =
      700371019156202161858830642 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 101 102 =
      0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk35 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 102 103 =
      6243269397427519032338039 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 102 103 =
      3253595820783999116410871669 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 102 103 =
      621043392112240259567758790 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 102 103 =
      0 := by
  decide +kernel

end Goldbach.DS4Mean

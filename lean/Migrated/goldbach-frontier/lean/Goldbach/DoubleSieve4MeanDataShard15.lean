import Goldbach.DoubleSieve4MeanDataCompute
import Goldbach.DoubleSieve4MeanDataGrid
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Mean

open Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk60 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [84, 86] 95 96 =
      8938285300829771088962 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [84, 86] 95 96 =
      0 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [84, 86] 95 96 =
      0 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [84, 86] 95 96 =
      9779721534948259511890 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk61 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [84] 87 88 =
      3394544715557659975007990 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [84] 87 88 =
      1105551887903515642701 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [84] 87 88 =
      0 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [84] 87 88 =
      5850983291032454518762493 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk62 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [84] 88 89 =
      2567364799522363224895305 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [84] 88 89 =
      251886174235256006799 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [84] 88 89 =
      0 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [84] 88 89 =
      4259603725435931440271119 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk63 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [84] 89 91 =
      4196892456690857696582284 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [84] 89 91 =
      5800171256696362378717 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [84] 89 91 =
      0 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [84] 89 91 =
      3261794236145381394514128 := by
  decide +kernel

end Goldbach.DS4Mean

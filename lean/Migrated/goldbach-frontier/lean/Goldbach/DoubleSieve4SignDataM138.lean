import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_93_99_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 93 99 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_93_100_101 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 93 100 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_93_101_103 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 93 101 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_93_103_106 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 93 103 106 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_93_106_113 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 93 106 113 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_93_113_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 93 113 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_94_94_0_363 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 87 94 94 0 363 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_94_94_363_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 87 94 94 363 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_94_95_96 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 94 95 96 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_94_96_97 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 94 96 97 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_94_97_98 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 94 97 98 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_94_98_99 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 94 98 99 = true := by
  decide +kernel

end Goldbach.DS4Sign

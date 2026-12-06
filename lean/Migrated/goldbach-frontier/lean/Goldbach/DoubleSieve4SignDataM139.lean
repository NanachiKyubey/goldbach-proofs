import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_94_99_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 94 99 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_94_100_101 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 94 100 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_94_101_103 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 94 101 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_94_103_106 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 94 103 106 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_94_106_114 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 94 106 114 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_94_114_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 94 114 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_95_95_96 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 95 95 96 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_95_96_97 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 95 96 97 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_95_97_98 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 95 97 98 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_95_98_99 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 95 98 99 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_95_99_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 95 99 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_95_100_102 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 95 100 102 = true := by
  decide +kernel

end Goldbach.DS4Sign

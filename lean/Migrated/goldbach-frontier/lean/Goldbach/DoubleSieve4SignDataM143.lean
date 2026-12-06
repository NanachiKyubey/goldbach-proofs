import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_101_104_111 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 101 104 111 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_101_111_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 101 111 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_102_102_106 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 102 102 106 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_102_106_124 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 102 106 124 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_102_124_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 102 124 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_103_103_108 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 103 103 108 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_103_108_139 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 103 108 139 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_103_139_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 103 139 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_104_104_114 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 104 104 114 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_104_114_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 104 114 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_105_105_122 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 105 105 122 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_105_122_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 105 122 641 = true := by
  decide +kernel

end Goldbach.DS4Sign

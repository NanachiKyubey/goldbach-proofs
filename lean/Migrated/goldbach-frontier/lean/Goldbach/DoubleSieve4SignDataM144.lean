import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_106_106_129 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 106 106 129 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_106_129_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 106 129 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_107_107_139 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 107 107 139 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_107_139_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 107 139 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_108_109 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 87 108 109 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_109_110 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 87 109 110 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_110_111 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 87 110 111 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_111_112 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 87 111 112 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_112_113 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 87 112 113 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_113_114 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 87 113 114 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_114_115 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 87 114 115 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_115_116 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 87 115 116 = true := by
  decide +kernel

end Goldbach.DS4Sign

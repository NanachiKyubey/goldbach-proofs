import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_105_110_111 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 105 110 111 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_105_111_113 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 105 111 113 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_105_113_115 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 105 113 115 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_105_115_118 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 105 115 118 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_105_118_122 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 105 118 122 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_105_122_139 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 105 122 139 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_105_139_641 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 105 139 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_106_106_107 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 106 106 107 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_106_107_108 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 106 107 108 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_106_108_109 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 106 108 109 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_106_109_110 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 106 109 110 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_106_110_111 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 106 110 111 = true := by
  decide +kernel

end Goldbach.DS4Sign

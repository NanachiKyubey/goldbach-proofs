import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_104_104_111 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 104 104 111 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_104_111_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 104 111 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_105_105_118 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 105 105 118 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_105_118_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 105 118 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_106_106_125 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 106 106 125 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_106_125_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 106 125 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_107_107_133 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 107 107 133 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_107_133_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 107 133 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_108_108_145 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 108 108 145 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_108_145_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 108 145 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_109_110 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 84 109 110 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_110_111 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 84 110 111 = true := by
  decide +kernel

end Goldbach.DS4Sign

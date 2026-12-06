import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_102_142_641 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 102 142 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_103_103_103_130 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 103 103 103 130 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_103_103_130_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 103 103 130 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_103_104_105 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 103 104 105 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_103_105_106 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 103 105 106 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_103_106_107 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 103 106 107 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_103_107_108 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 103 107 108 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_103_108_109 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 103 108 109 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_103_109_110 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 103 109 110 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_103_110_111 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 103 110 111 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_103_111_112 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 103 111 112 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_103_112_114 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 103 112 114 = true := by
  decide +kernel

end Goldbach.DS4Sign

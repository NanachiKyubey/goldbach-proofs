import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_100_102_102_117 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 100 102 102 117 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_100_102_117_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 100 102 117 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_100_103_103_124 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 100 103 103 124 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_100_103_124_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 100 103 124 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_100_104_104_134 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 100 104 104 134 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_100_104_134_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 100 104 134 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_100_105_106 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 100 105 106 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_100_106_107 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 100 106 107 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_100_107_108 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 100 107 108 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_100_108_109 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 100 108 109 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_100_109_110 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 100 109 110 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_100_110_111 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 100 110 111 = true := by
  decide +kernel

end Goldbach.DS4Sign

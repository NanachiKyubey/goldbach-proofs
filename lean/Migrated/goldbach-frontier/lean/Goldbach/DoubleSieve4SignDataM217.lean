import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_94_104_104_124 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 94 104 104 124 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_94_104_124_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 94 104 124 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_94_105_105_132 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 94 105 105 132 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_94_105_132_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 94 105 132 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_94_106_106_215 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 94 106 106 215 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_94_106_215_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 94 106 215 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_94_107_108 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 94 107 108 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_94_108_109 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 94 108 109 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_94_109_110 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 94 109 110 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_94_110_111 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 94 110 111 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_94_111_112 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 94 111 112 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_94_112_113 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 94 112 113 = true := by
  decide +kernel

end Goldbach.DS4Sign

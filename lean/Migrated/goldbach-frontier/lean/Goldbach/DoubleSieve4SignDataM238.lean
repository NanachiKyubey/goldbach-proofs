import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_101_103_103_126 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 101 103 103 126 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_101_103_126_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 101 103 126 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_101_104_104_137 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 101 104 104 137 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_101_104_137_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 101 104 137 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_101_105_106 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 101 105 106 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_101_106_107 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 101 106 107 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_101_107_108 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 101 107 108 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_101_108_109 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 101 108 109 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_101_109_110 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 101 109 110 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_101_110_111 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 101 110 111 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_101_111_112 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 101 111 112 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_101_112_113 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 101 112 113 = true := by
  decide +kernel

end Goldbach.DS4Sign

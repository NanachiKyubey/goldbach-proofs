import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_83_100_101 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 83 100 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_83_101_102 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 83 101 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_83_102_103 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 83 102 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_83_103_104 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 83 103 104 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_83_104_106 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 83 104 106 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_83_106_108 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 83 106 108 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_83_108_112 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 83 108 112 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_83_112_129 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 83 112 129 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_83_129_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 83 129 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_84_84_0_85 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 84 84 0 85 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_84_84_85_86 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 84 84 85 86 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_84_84_86_87 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 84 84 86 87 = true := by
  decide +kernel

end Goldbach.DS4Sign

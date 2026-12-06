import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_84_101_102 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 84 101 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_84_102_103 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 84 102 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_84_103_104 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 84 103 104 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_84_104_106 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 84 104 106 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_84_106_108 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 84 106 108 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_84_108_112 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 84 108 112 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_84_112_131 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 84 112 131 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_84_131_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 84 131 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_85_85_0_86 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 85 85 0 86 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_85_85_86_87 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 85 85 86 87 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_85_85_87_89 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 85 85 87 89 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_85_85_89_92 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 85 85 89 92 = true := by
  decide +kernel

end Goldbach.DS4Sign

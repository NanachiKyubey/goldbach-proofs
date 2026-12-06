import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_85_99_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 85 99 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_85_100_101 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 85 100 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_85_101_102 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 85 101 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_85_102_103 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 85 102 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_85_103_104 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 85 103 104 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_85_104_106 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 85 104 106 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_85_106_109 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 85 106 109 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_85_109_116 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 85 109 116 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_85_116_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 85 116 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_86_86_0_87 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 86 86 0 87 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_86_86_87_89 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 86 86 87 89 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_86_86_89_93 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 86 86 89 93 = true := by
  decide +kernel

end Goldbach.DS4Sign

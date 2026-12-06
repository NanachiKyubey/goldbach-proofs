import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_97_99_102_109 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 97 99 102 109 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_97_99_109_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 97 99 109 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_97_100_100_104 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 97 100 100 104 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_97_100_104_122 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 97 100 104 122 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_97_100_122_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 97 100 122 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_97_101_101_106 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 97 101 101 106 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_97_101_106_139 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 97 101 106 139 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_97_101_139_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 97 101 139 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_97_102_102_113 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 97 102 102 113 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_97_102_113_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 97 102 113 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_97_103_103_120 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 97 103 103 120 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_97_103_120_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 97 103 120 641 = true := by
  decide +kernel

end Goldbach.DS4Sign

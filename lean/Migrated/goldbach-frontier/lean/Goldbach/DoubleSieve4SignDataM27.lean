import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_90_97_98 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 90 97 98 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_90_98_99 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 90 98 99 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_90_99_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 90 99 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_90_100_101 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 90 100 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_90_101_102 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 90 101 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_90_102_103 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 90 102 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_90_103_105 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 90 103 105 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_90_105_108 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 90 105 108 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_90_108_116 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 90 108 116 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_90_116_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 90 116 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_91_91_0_106 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 91 91 0 106 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_91_91_106_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 91 91 106 641 = true := by
  decide +kernel

end Goldbach.DS4Sign

import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_94_99_105_123 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 94 99 105 123 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_94_99_123_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 94 99 123 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_94_100_100_103 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 94 100 100 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_94_100_103_112 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 94 100 103 112 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_94_100_112_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 94 100 112 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_94_101_101_105 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 94 101 101 105 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_94_101_105_126 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 94 101 105 126 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_94_101_126_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 94 101 126 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_94_102_102_109 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 94 102 102 109 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_94_102_109_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 94 102 109 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_94_103_103_116 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 94 103 103 116 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_94_103_116_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 94 103 116 641 = true := by
  decide +kernel

end Goldbach.DS4Sign

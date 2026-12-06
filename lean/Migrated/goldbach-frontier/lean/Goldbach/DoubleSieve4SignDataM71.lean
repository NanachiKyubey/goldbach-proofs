import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_100_105_112 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 100 105 112 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_100_112_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 100 112 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_101_101_103 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 101 101 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_101_103_106 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 101 103 106 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_101_106_119 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 101 106 119 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_101_119_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 101 119 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_102_102_105 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 102 102 105 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_102_105_114 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 102 105 114 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_102_114_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 102 114 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_103_103_107 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 103 103 107 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_103_107_127 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 103 107 127 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_103_127_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 103 127 641 = true := by
  decide +kernel

end Goldbach.DS4Sign

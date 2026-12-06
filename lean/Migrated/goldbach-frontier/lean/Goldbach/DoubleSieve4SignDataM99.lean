import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_100_100_102 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 100 100 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_100_102_105 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 100 102 105 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_100_105_113 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 100 105 113 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_100_113_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 100 113 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_101_101_103 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 101 101 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_101_103_107 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 101 103 107 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_101_107_126 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 101 107 126 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_101_126_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 101 126 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_102_102_105 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 102 102 105 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_102_105_115 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 102 105 115 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_102_115_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 102 115 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_103_103_107 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 103 103 107 = true := by
  decide +kernel

end Goldbach.DS4Sign

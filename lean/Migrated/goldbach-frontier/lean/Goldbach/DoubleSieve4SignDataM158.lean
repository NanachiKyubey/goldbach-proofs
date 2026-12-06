import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_97_98_99 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 97 98 99 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_97_99_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 97 99 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_97_100_102 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 97 100 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_97_102_105 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 97 102 105 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_97_105_113 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 97 105 113 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_97_113_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 97 113 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_98_98_99 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 98 98 99 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_98_99_101 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 98 99 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_98_101_103 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 98 101 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_98_103_107 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 98 103 107 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_98_107_126 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 98 107 126 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_98_126_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 98 126 641 = true := by
  decide +kernel

end Goldbach.DS4Sign

import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_99_99_101 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 99 99 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_99_101_104 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 99 101 104 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_99_104_113 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 99 104 113 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_99_113_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 99 113 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_100_100_102 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 100 100 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_100_102_106 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 100 102 106 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_100_106_126 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 100 106 126 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_100_126_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 100 126 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_101_101_104 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 101 101 104 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_101_104_116 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 101 104 116 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_101_116_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 101 116 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_102_102_107 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 102 102 107 = true := by
  decide +kernel

end Goldbach.DS4Sign

import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_98_102_104 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 98 102 104 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_98_104_108 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 98 104 108 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_98_108_126 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 98 108 126 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_98_126_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 98 126 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_99_99_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 99 99 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_99_100_102 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 99 100 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_99_102_104 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 99 102 104 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_99_104_108 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 99 104 108 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_99_108_128 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 99 108 128 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_99_128_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 99 128 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_100_100_102 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 100 100 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_100_102_105 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 100 102 105 = true := by
  decide +kernel

end Goldbach.DS4Sign

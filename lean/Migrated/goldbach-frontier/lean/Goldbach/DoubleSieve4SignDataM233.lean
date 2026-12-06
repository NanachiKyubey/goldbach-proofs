import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_98_120_124 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 98 120 124 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_98_124_142 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 98 124 142 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_98_142_641 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 98 142 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_99_99_99_102 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 99 99 99 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_99_99_102_111 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 99 99 102 111 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_99_99_111_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 99 99 111 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_99_100_100_104 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 99 100 100 104 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_99_100_104_125 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 99 100 104 125 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_99_100_125_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 99 100 125 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_99_101_101_108 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 99 101 101 108 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_99_101_108_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 99 101 108 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_99_102_102_115 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 99 102 102 115 = true := by
  decide +kernel

end Goldbach.DS4Sign

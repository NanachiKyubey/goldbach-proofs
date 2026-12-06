import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_100_111_112 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 100 111 112 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_100_112_113 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 100 112 113 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_100_113_115 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 100 113 115 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_100_115_117 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 100 115 117 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_100_117_120 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 100 117 120 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_100_120_125 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 100 120 125 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_100_125_157 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 100 125 157 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_100_157_641 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 100 157 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_101_101_101_110 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 101 101 101 110 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_101_101_110_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 101 101 110 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_101_102_102_118 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 101 102 102 118 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_101_102_118_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 101 102 118 641 = true := by
  decide +kernel

end Goldbach.DS4Sign

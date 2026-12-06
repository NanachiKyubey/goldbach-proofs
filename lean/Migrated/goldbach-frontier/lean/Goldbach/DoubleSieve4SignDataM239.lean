import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_101_113_115 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 101 113 115 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_101_115_117 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 101 115 117 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_101_117_120 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 101 117 120 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_101_120_125 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 101 120 125 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_101_125_159 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 101 125 159 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_101_159_641 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 101 159 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_102_102_102_119 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 102 102 102 119 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_102_102_119_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 102 102 119 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_102_103_103_128 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 102 103 103 128 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_102_103_128_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 102 103 128 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_102_104_104_143 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 102 104 104 143 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_102_104_143_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 102 104 143 641 = true := by
  decide +kernel

end Goldbach.DS4Sign

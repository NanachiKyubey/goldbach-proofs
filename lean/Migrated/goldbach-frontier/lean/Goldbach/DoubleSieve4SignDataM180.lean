import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_92_95_96 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 92 95 96 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_92_96_97 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 92 96 97 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_92_97_98 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 92 97 98 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_92_98_99 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 92 98 99 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_92_99_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 92 99 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_92_100_102 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 92 100 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_92_102_104 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 92 102 104 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_92_104_108 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 92 104 108 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_92_108_126 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 92 108 126 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_92_126_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 92 126 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_93_93_0_118 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 90 93 93 0 118 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_93_93_118_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 90 93 93 118 641 = true := by
  decide +kernel

end Goldbach.DS4Sign

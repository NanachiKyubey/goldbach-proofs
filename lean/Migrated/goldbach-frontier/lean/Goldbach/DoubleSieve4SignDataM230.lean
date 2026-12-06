import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_97_114_116 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 97 114 116 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_97_116_118 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 97 116 118 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_97_118_121 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 97 118 121 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_97_121_126 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 97 121 126 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_97_126_159 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 97 126 159 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_97_159_641 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 97 159 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_98_98_98_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 98 98 98 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_98_98_100_103 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 98 98 100 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_98_98_103_115 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 98 98 103 115 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_98_98_115_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 98 98 115 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_98_99_99_102 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 98 99 99 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_98_99_102_110 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 98 99 102 110 = true := by
  decide +kernel

end Goldbach.DS4Sign

import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_93_98_106_126 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 93 98 106 126 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_93_98_126_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 93 98 126 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_93_99_99_101 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 93 99 99 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_93_99_101_104 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 93 99 101 104 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_93_99_104_116 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 93 99 104 116 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_93_99_116_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 93 99 116 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_93_100_100_103 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 93 100 100 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_93_100_103_111 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 93 100 103 111 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_93_100_111_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 93 100 111 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_93_101_101_105 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 93 101 101 105 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_93_101_105_124 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 93 101 105 124 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_93_101_124_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 93 101 124 641 = true := by
  decide +kernel

end Goldbach.DS4Sign

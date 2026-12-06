import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_96_126_157 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 96 126 157 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_96_157_641 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 96 157 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_97_97_97_99 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 97 97 97 99 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_97_97_99_101 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 97 97 99 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_97_97_101_105 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 97 97 101 105 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_97_97_105_124 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 97 97 105 124 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_97_97_124_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 97 97 124 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_97_98_98_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 97 98 98 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_97_98_100_103 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 97 98 100 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_97_98_103_113 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 97 98 103 113 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_97_98_113_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 97 98 113 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_97_99_99_102 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 97 99 99 102 = true := by
  decide +kernel

end Goldbach.DS4Sign

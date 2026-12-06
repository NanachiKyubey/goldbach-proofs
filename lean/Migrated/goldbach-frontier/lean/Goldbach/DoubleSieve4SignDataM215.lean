import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_94_97_97_98 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 94 97 97 98 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_94_97_98_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 94 97 98 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_94_97_100_102 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 94 97 100 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_94_97_102_106 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 94 97 102 106 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_94_97_106_126 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 94 97 106 126 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_94_97_126_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 94 97 126 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_94_98_98_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 94 98 98 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_94_98_100_103 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 94 98 100 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_94_98_103_110 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 94 98 103 110 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_94_98_110_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 94 98 110 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_94_99_99_101 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 94 99 99 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_94_99_101_105 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 94 99 101 105 = true := by
  decide +kernel

end Goldbach.DS4Sign

import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_91_100_101 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 91 100 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_91_101_102 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 91 101 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_91_102_104 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 91 102 104 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_91_104_106 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 91 104 106 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_91_106_110 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 91 106 110 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_91_110_129 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 91 110 129 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_91_129_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 91 129 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_92_92_0_110 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 84 92 92 0 110 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_92_92_110_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 84 92 92 110 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_92_93_0_113 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 84 92 93 0 113 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_92_93_113_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 84 92 93 113 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_92_94_0_116 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 84 92 94 0 116 = true := by
  decide +kernel

end Goldbach.DS4Sign

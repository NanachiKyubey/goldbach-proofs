import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_88_98_99 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 88 98 99 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_88_99_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 88 99 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_88_100_101 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 88 100 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_88_101_102 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 88 101 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_88_102_103 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 88 102 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_88_103_105 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 88 103 105 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_88_105_108 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 88 105 108 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_88_108_115 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 88 108 115 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_88_115_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 88 115 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_89_89_0_97 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 84 89 89 0 97 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_89_89_97_121 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 84 89 89 97 121 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_89_89_121_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 84 89 89 121 641 = true := by
  decide +kernel

end Goldbach.DS4Sign

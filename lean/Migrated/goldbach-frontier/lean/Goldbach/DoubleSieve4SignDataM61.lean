import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_90_97_98 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 90 97 98 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_90_98_99 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 90 98 99 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_90_99_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 90 99 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_90_100_101 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 90 100 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_90_101_102 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 90 101 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_90_102_104 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 90 102 104 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_90_104_106 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 90 104 106 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_90_106_110 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 90 106 110 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_90_110_128 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 90 110 128 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_90_128_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 90 128 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_91_91_0_106 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 84 91 91 0 106 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_91_91_106_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 84 91 91 106 641 = true := by
  decide +kernel

end Goldbach.DS4Sign

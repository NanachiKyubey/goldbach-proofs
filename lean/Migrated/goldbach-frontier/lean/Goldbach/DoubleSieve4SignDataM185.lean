import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_98_104_111 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 98 104 111 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_98_111_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 98 111 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_99_99_101 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 99 99 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_99_101_104 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 99 101 104 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_99_104_112 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 99 104 112 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_99_112_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 99 112 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_100_100_102 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 100 100 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_100_102_106 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 100 102 106 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_100_106_125 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 100 106 125 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_100_125_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 100 125 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_101_101_104 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 101 101 104 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_101_104_114 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 101 104 114 = true := by
  decide +kernel

end Goldbach.DS4Sign

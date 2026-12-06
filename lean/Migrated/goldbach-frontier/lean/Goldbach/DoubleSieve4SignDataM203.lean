import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_92_98_102_106 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 92 98 102 106 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_92_98_106_125 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 92 98 106 125 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_92_98_125_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 92 98 125 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_92_99_99_101 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 92 99 99 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_92_99_101_104 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 92 99 101 104 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_92_99_104_114 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 92 99 104 114 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_92_99_114_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 92 99 114 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_92_100_100_103 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 92 100 100 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_92_100_103_110 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 92 100 103 110 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_92_100_110_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 92 100 110 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_92_101_101_105 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 92 101 101 105 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_92_101_105_123 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 92 101 105 123 = true := by
  decide +kernel

end Goldbach.DS4Sign

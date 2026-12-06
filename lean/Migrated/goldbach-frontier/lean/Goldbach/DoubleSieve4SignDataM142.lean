import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_98_105_113 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 98 105 113 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_98_113_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 98 113 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_99_99_101 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 99 99 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_99_101_103 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 99 101 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_99_103_107 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 99 103 107 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_99_107_126 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 99 107 126 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_99_126_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 99 126 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_100_100_102 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 100 100 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_100_102_105 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 100 102 105 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_100_105_115 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 100 105 115 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_100_115_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 100 115 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_101_101_104 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 101 101 104 = true := by
  decide +kernel

end Goldbach.DS4Sign

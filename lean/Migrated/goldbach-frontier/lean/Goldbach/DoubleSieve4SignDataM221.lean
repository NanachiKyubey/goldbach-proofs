import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_95_100_103_113 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 95 100 103 113 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_95_100_113_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 95 100 113 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_95_101_101_105 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 95 101 101 105 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_95_101_105_127 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 95 101 105 127 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_95_101_127_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 95 101 127 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_95_102_102_110 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 95 102 102 110 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_95_102_110_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 95 102 110 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_95_103_103_117 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 95 103 103 117 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_95_103_117_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 95 103 117 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_95_104_104_125 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 95 104 104 125 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_95_104_125_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 95 104 125 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_95_105_105_134 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 95 105 105 134 = true := by
  decide +kernel

end Goldbach.DS4Sign

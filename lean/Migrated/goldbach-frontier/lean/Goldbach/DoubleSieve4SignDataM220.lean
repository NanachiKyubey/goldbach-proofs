import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_95_97_100_103 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 95 97 100 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_95_97_103_110 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 95 97 103 110 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_95_97_110_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 95 97 110 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_95_98_98_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 95 98 98 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_95_98_100_103 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 95 98 100 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_95_98_103_111 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 95 98 103 111 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_95_98_111_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 95 98 111 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_95_99_99_101 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 95 99 99 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_95_99_101_105 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 95 99 101 105 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_95_99_105_124 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 95 99 105 124 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_95_99_124_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 95 99 124 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_95_100_100_103 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 95 100 100 103 = true := by
  decide +kernel

end Goldbach.DS4Sign

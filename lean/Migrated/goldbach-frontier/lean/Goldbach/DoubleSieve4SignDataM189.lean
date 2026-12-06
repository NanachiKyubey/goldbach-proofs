import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_91_98_99 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 91 98 99 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_91_99_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 91 99 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_91_100_102 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 91 100 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_91_102_104 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 91 102 104 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_91_104_108 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 91 104 108 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_91_108_126 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 91 108 126 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_91_126_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 91 126 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_92_92_0_113 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 91 92 92 0 113 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_92_92_113_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 91 92 92 113 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_92_93_0_118 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 91 92 93 0 118 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_92_93_118_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 91 92 93 118 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_92_94_95 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 92 94 95 = true := by
  decide +kernel

end Goldbach.DS4Sign

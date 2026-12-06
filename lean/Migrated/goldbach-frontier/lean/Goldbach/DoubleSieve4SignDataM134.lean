import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_90_102_104 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 90 102 104 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_90_104_107 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 90 104 107 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_90_107_115 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 90 107 115 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_90_115_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 90 115 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_91_91_0_108 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 87 91 91 0 108 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_91_91_108_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 87 91 91 108 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_91_92_0_110 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 87 91 92 0 110 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_91_92_110_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 87 91 92 110 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_91_93_0_114 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 87 91 93 0 114 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_91_93_114_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 87 91 93 114 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_91_94_0_119 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 87 91 94 0 119 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_91_94_119_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 87 91 94 119 641 = true := by
  decide +kernel

end Goldbach.DS4Sign

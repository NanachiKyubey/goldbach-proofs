import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_114_115 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 86 114 115 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_115_116 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 86 115 116 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_116_118 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 86 116 118 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_118_120 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 86 118 120 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_120_123 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 86 120 123 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_123_127 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 86 123 127 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_127_144 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 86 127 144 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_144_641 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 86 144 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_87_87_0_90 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 87 87 87 0 90 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_87_87_90_100 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 87 87 87 90 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_87_87_100_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 87 87 87 100 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_87_88_0_93 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 87 87 88 0 93 = true := by
  decide +kernel

end Goldbach.DS4Sign

import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_86_103_105 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 86 103 105 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_86_105_108 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 86 105 108 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_86_108_115 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 86 108 115 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_86_115_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 86 115 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_87_87_0_90 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 86 87 87 0 90 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_87_87_90_100 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 86 87 87 90 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_87_87_100_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 86 87 87 100 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_87_88_0_93 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 86 87 88 0 93 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_87_88_93_109 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 86 87 88 93 109 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_87_88_109_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 86 87 88 109 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_87_89_0_97 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 86 87 89 0 97 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_87_89_97_121 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 86 87 89 97 121 = true := by
  decide +kernel

end Goldbach.DS4Sign
